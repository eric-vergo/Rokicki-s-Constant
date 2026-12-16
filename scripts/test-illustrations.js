// Released under Apache 2.0 license as described in the file LICENSE.
// Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)
//
// Run in the browser console on each of BinaryExpansion, CharacterSums, EulerProduct,
// PartialSums, PrimeNumberTheorem and RokickiConstant with the side-by-side layout active.
// Measure a copy so that folded proofs stay folded.
(() => {
  const examples = document.querySelectorAll("main .rok-illustration");
  if (!examples.length) throw Error("Missing mathematical illustration");
  const rem = parseFloat(getComputedStyle(document.documentElement).fontSize);
  for (const example of examples) {
    const copy = example.cloneNode(true);
    const row = copy.firstElementChild;
    const [formula, explanation] = row.children;
    if (row.children.length !== 2 || !formula.querySelector(".display math, .katex-display math")
        || !explanation.textContent.trim()) {
      throw Error("Expected accessible display math followed by its explanation");
    }
    copy.style.cssText = "position:absolute;visibility:hidden;left:0;top:0";
    document.querySelector("main").append(copy);
    try {
      for (const width of [320, 34 * rem - 1, 34 * rem, 48 * rem]) {
        copy.style.width = width + "px";
        const a = formula.getBoundingClientRect();
        const b = explanation.getBoundingClientRect();
        const beside = a.right <= b.left && a.top < b.bottom && b.top < a.bottom;
        if (row.scrollWidth > row.clientWidth + 1 || (!beside && b.top < a.bottom - 1)) {
          throw Error("Overlap or overflow at " + width);
        }
        if (width < 34 * rem && beside) throw Error("Expected stacked paragraphs at " + width);
        if (width >= 34 * rem && !beside && formula.querySelector("svg")?.width.baseVal.value
            < width - 20 * rem) {
          throw Error("Expected room for a pair at " + width);
        }
      }
    } finally {
      copy.remove();
    }
  }
  return examples.length;
})();
