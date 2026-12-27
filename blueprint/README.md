# Blueprint

The blueprint of this project is written with
[Verso Blueprint](https://github.com/leanprover/verso-blueprint), the Verso-based successor of
`leanblueprint`, in the version of the fork
[eric-vergo/verso-blueprint](https://github.com/eric-vergo/verso-blueprint) (for Lean `v4.36.0`). The fork adds the side-by-side layout (each statement beside the Lean source
of its declarations, with the prose proof and the Lean proof opened by one toggle), formulas
typeset when the site is built, a Project Stats page and headline cards for the Comparator
challenges. See `lakefile.toml` for the exact revisions of Verso Blueprint, Verso, SubVerso,
PILean and its Verso adapter.
The dependency graph is laid out and drawn while the site is built, by the Lean library
[PILean](https://github.com/eric-vergo/PILean) (which the fork requires, at the revision recorded in
`lake-manifest.json`), so the page ships no graph-layout program.

## Layout

| File | Role |
|---|---|
| `BlueprintMain.lean` (repository root) | generator entry point; `lake exe vbp build` finds it there. It turns on the side-by-side layout and adds a link to this repository to the sidebar |
| `blueprint/RokickiBlueprint.lean` | top-level document: title, chapter list, dependency graph, progress summary |
| `blueprint/RokickiBlueprint/*.lean` | one module per chapter, and the modules of the next rows |
| `Domains.lean`, `Figures.lean` | the diagram of the continuation argument and the table of figures for the generator |
| `Illustration.lean` | the `:::illustration` directive |
| `Recipe.lean` | the commands on the page of a figure, for this project |
| `Notices.lean` | the notices of KaTeX's fonts and of the components under the Apache License, for the page "Third-party notices" (`ThirdParty.lean`) |

The blueprint is the Lake library `RokickiBlueprint` (`srcDir = "blueprint"`). It is not a default
target, so `lake build` does not build it.

## Building

From the repository root, after `lake exe cache get` (the first build also compiles Verso and
Verso Blueprint):

```bash
lake exe vbp build            # writes the site to _out/site/html-multi/
lake exe vbp build --serve    # same, then serves it at http://localhost:8000 (or the next free port)
```

To view a site that is already built without rebuilding:

```bash
python3 -m http.server --directory _out/site/html-multi 8000
```

then open <http://localhost:8000>. (Opening `index.html` directly from disk does not work well:
the previews and the graph load data with `fetch`.) The dependency graph, the progress summary and
the Project Stats page are pages of the site.

Other useful commands:

```bash
lake build RokickiBlueprint   # elaborate the blueprint only (fast feedback while writing)
lake exe vbp query labels     # list the blueprint nodes
lake exe vbp query work-queue # nodes that are ready to be worked on
lake exe vbp check            # check the consistency of the generated site
lake exe vbp build --pdf      # also build _out/site/pdf/main.pdf (needs lualatex)
```

`_out/` is ignored by git. The site needs no network access when it is viewed: its scripts,
styles and fonts are part of it, and every link inside it is relative, so it also works from a
sub-path such as the GitHub Pages address.

`require mathlib` comes after the blueprint requirements in `lakefile.toml` on purpose: the last
requirement's pins of shared dependencies (ProofWidgets, Plausible) win, which keeps them equal to
Mathlib's and keeps `lake exe cache get` working. `subverso` and `verso` are required before
`VersoBlueprint` so that the workspace uses the forks' commits named above. To move the blueprint
tool to a newer commit, change the `rev` of `VersoBlueprint` (and, if its own `lake-manifest.json`
asks for them, those of `verso` and `subverso`), run `lake update VersoBlueprint verso subverso`,
and check afterwards that the Mathlib, ProofWidgets and Plausible entries of `lake-manifest.json`
did not change. `pilean` and `pilean-verso` are two packages of one repository: give both the same
`rev`, and run `lake update pilean pilean-verso`.

## Publishing

`.github/workflows/blueprint.yml` builds the project and the site on every push to `main` (and
when started by hand from the Actions tab) and publishes the site with GitHub Pages at
<https://eric-vergo.github.io/Rokicki-s-Constant/>. It runs `scripts/ci-pages.sh`, which builds the
default targets, `RokickiConstantPNT`, `ComparatorChallenge`, `PrimeSeriesChallenge` and
`PrimeSeriesSolution`, checks the layout of the Comparator challenges (`lake exe vbp comparator-check`), then builds the site, and fails when a
build fails, `lake exe vbp check` reports a problem with the generated site, or the Project Stats
page does not show both judged theorems, `rho_irrational` and
`RokickiConstant.PNT.irrational_prime_series`, as proved with both kernel checkers accepting the
replay. The workflow then checks the Lean sources with `scripts/check-sources.lean` and the site
with `scripts/check-site.py`, and with `scripts/check-search.py` that the site's search works in Chromium
and in WebKit, the engine of Safari, with its result list inside the window.

## Writing

The chapter files are ordinary (non-`module`) Lean files, unlike the development. A module may only
import modules, and Verso Blueprint (`VersoBlueprint`) is not one yet at this version. Also, a
non-module file sees the proofs of the modules it imports, which lets the blueprint check that
the linked declarations are free of `sorry`. A module importing them normally would only see their
statements.

`blueprint/RokickiBlueprint/RokickiConstant.lean` contains a worked example: a definition and a
theorem, both linked to Lean declarations with `(lean := "...")`, and a dependency `{uses "..."}[]`
between them. The status colours of the graph are computed from the linked Lean declarations
(complete, contains `sorry`, missing); there is no manual `\leanok`. See the
[manual](https://github.com/eric-vergo/verso-blueprint/blob/v4.36.0/doc/MANUAL.md) for the full
syntax.

Statements, proofs and captions have the text face of the chapter prose, and nodes lie on the
page without a surface of their own. A display equation is centred, in the text colour. Two kinds
of illustration interrupt the text:

* `:::illustration` (`blueprint/RokickiBlueprint/Illustration.lean`) takes a display equation and
  one paragraph, and sets the paragraph below the equation in the reading column.
* `:::figure` shows a picture drawn by PILean, at the full width of its column, with the caption
  and the source line below it, aligned to the left. `Pictures.domains`
  (`blueprint/RokickiBlueprint/Domains.lean`) is the one picture of the site. Its labels are LaTeX.
