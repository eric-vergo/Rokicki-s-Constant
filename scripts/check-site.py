# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, Claude Opus 5.6 (Anthropic)
"""Check what the rendered blueprint says, from its files.

    python3 -I scripts/check-site.py SITE

SITE is the generator's `html-multi` folder. The checks are:

* the code shown for a declaration has every binder of its full type, which the site keeps for the
  text that appears over the declaration's name;
* the dependency graph has an edge from the odd primes to the digits, and from the equality of the
  two definitions of rho to both proofs of the main theorem;
* the page of each figure gives the commands of this project, and the folder they name is in the
  site;
* the page "Third-party notices" names each component that the site ships, with its
  copyright line where its licence asks for one.

Exit status 0 when all of them hold, 1 otherwise.
"""
import html
import json
import re
import sys
from pathlib import Path

# The definitions and proofs that must be connected in the graph: (used node, user, part).
EDGES = [("odd_prime", "digit", "statement"), ("rho_eq", "main", "proof"),
         ("rho_eq", "main_pnt", "proof")]
# A file of the site, by a pattern, and the notice that must go with it.
NOTICES = [("katex.js", "Khan Academy and other contributors"),
           ("KaTeX_*", "with Reserved Font Names KaTeX_AMS"),
           ("tippy*.js", "atomiks"), ("popper*.js", "Federico Zivolo"),
           ("fuzzysort*.js", "Stephen Kamenar"), ("elasticlunr*.js", "Wei Song"),
           ("unicode-input*.js", "@leanprover/unicode-input"),
           ("search-box.js", "World Wide Web Consortium")]
RECIPE = ["lake exe cache get", "lake exe vbp build", "lake exe pilean-verify {}",
          "lake lean BlueprintMain.lean -- --run BlueprintMain.lean --check-figures {}"]
OUTPUT = "_out/site/html-multi/"
OPEN, CLOSE = "([{⦃", ")]}⦄"


def plain(markup):
    """The text of a piece of HTML."""
    return html.unescape(re.sub(r"<[^>]*>", "", markup))


def binders(signature):
    """The names bound in the groups before the colon of `signature`, the text after a name."""
    names, depth, start = [], 0, 0
    for i, c in enumerate(signature):
        if depth == 0 and c == ":":
            break
        if c in OPEN:
            start = i + 1 if depth == 0 else start
            depth += 1
        elif c in CLOSE:
            depth -= 1
            if depth == 0:
                group = signature[start:i]
                # an anonymous instance is compared as a whole
                names += group.split(":")[0].split() if ":" in group else [group]
    return names


def hidden(page, docs):
    """`(shown, problems)`: the number of declarations whose code `page` shows, and for each that
    lacks a binder of its full type a line."""
    shown, problems = 0, []
    for block in re.split(r'<div class="bp_decl_source ', page)[1:]:
        name = html.unescape(re.search(r'data-lean-decl="([^"]*)"', block)[1])
        code = block[block.index("<code"):]
        token = re.search(r'data-binding="const-%s" data-verso-hover="(\d+)">[^<]*</span>'
                          % re.escape(html.escape(name)), code)
        if not token or token[1] not in docs:
            problems.append(f"{name}: no full type to compare the code with")
            continue
        full = plain(re.match(r"<code>(.*?)</code>", docs[token[1]], re.S)[1])
        shown += 1
        # the binders that `∀` introduces in the type of the source are binders of the full type
        source = plain(code[token.end():]).split(":=")[0]
        lacking = [n for n in binders(re.sub(r"^\.\{[^}]*\}", "", full.split(name, 1)[-1]))
                   if n not in binders(source) and not re.search(r"∀[^,]*\b%s\b" % re.escape(n), source)]
        if lacking:
            problems.append(f"{name}: the code does not show {', '.join(lacking)}")
    return shown, problems


def recipe_problems(site):
    """What is wrong with the commands on the pages of the figures."""
    problems, found = [], 0
    for path in sorted(site.glob("Figures/*/index.html")):
        found += 1
        section = re.search(r'<section class="pilean-page-reproduce".*?</section>',
                            path.read_text(encoding="utf-8"), re.S)
        code = re.search(r"<pre.*?</pre>", section[0], re.S) if section else None
        commands = plain(code[0]).split("\n") if code else []
        if commands and re.fullmatch("git checkout [0-9a-f]{40}", commands[0]):
            commands = commands[1:]
        folder = commands[-1].split()[-1] if commands else ""
        if commands != [c.format(folder) for c in RECIPE]:
            problems.append(f"{path.parent.name}: not the commands of this project: {commands}")
        elif not folder.startswith(OUTPUT) or not (site / folder[len(OUTPUT):]).is_dir():
            problems.append(f"{path.parent.name}: the site has no folder {folder}")
    return problems or ([] if found else ["no page of a figure"])


def notice_problems(site):
    """The components of the site without a notice."""
    page = site / "Third-party-notices/index.html"
    text = " ".join(plain(page.read_text(encoding="utf-8")).split()) if page.is_file() else ""
    problems = []
    for pattern, notice in NOTICES:
        if not any(site.rglob(pattern)):
            problems.append(f"no file {pattern} in the site: is its notice still needed?")
        elif notice not in text:
            problems.append(f"no notice for {pattern} ({notice})")
    return problems


def main(argv):
    if len(argv) != 2 or not (Path(argv[1]) / "index.html").is_file():
        print(__doc__)
        return 2
    site = Path(argv[1])
    docs = json.loads((site / "-verso-docs.json").read_text(encoding="utf-8"))
    problems, shown = [], 0
    for path in sorted(site.rglob("index.html")):
        n, found = hidden(path.read_text(encoding="utf-8"), docs)
        shown += n
        problems += [p for p in found if p not in problems]
    if not shown:
        problems.append("the site shows no declaration")
    manifest = json.loads(
        (site / "-verso-data/blueprint-manifest.json").read_text(encoding="utf-8"))
    edges = {(e["source"], e["target"], axis)
             for g in manifest["graphs"] for e in g["edges"] for axis in e["axes"]}
    problems += [f"no edge from {a} to the {part} of {b}" for a, b, part in EDGES
                 if (a, b, part) not in edges]
    problems += recipe_problems(site) + notice_problems(site)
    for problem in problems:
        print(problem, file=sys.stderr)
    print(f"{shown} displayed declarations checked, {len(problems)} problems")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
