# Erdős Problem 1148 (Weaker Bounded Representation by $x^2 + y^2 - z^2$)

## Overview & Original Problem
Erdős Problem 1148 asks whether every sufficiently large integer $n$ can be written as $n = x^2 + y^2 - z^2$ with $\max(x^2, y^2, z^2) \le n$. In the Budapest 1999 problem booklet (*Some of Paul's favorite problems*, `[Va99]`), it is noted that relaxing the bound from $\le n$ to $\le n + 2\sqrt{n}$ makes the representation hold for every natural number $n \in \mathbb{N}$ by an elementary construction.

## Formalized Statement(s)
Target declaration adapted verbatim from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/056f89f594851aeec2851ae99654f0fc7237f683/FormalConjectures/ErdosProblems/1148.lean) (commit `056f89f594851aeec2851ae99654f0fc7237f683`):
- `Erdos1148.erdos_1148.variants.weaker` (with shared predicate `Erdos1148.erdos_1148_weaker_prop`)

- **Scope**: Complete proof of the universal weaker variant `Erdos1148.erdos_1148.variants.weaker` (`∀ n : ℕ, erdos_1148_weaker_prop n`); 0 `sorry` in `Solution.lean` (uses only the three standard Lean 4 axioms `propext`, `Classical.choice`, `Quot.sound`); `Challenge.lean` intentionally retains the `sorry` placeholder for comparator statement verification.
- **Conditionality**: Unconditional.

## Mathematical Sources & Existing Formalizations
- **Original Source**: Various, *Some of Paul's favorite problems*, booklet produced for the conference "Paul Erdős and his mathematics", Budapest, July 1999 (`[Va99]`); see [erdosproblems.com/1148](https://www.erdosproblems.com/1148).
- **Upstream Statement**: `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/1148.lean` (commit `056f89f594851aeec2851ae99654f0fc7237f683`).
- **Existing Lean Formalizations**: The asymptotic main conjecture `erdos_1148` (`∀ᶠ n in atTop, Erdos1148Prop n`) has a linked Lean 4 formalization in `plby/lean-proofs`; no prior Lean 4 formalization is known for the universal weaker variant `Erdos1148.erdos_1148.variants.weaker` at commit `056f89f594851aeec2851ae99654f0fc7237f683`.

## Proof Strategy
Given any $n \in \mathbb{N}$, set $k = \lfloor \sqrt{n} \rfloor$ and $r = n - k^2$, so $0 \le r \le 2k$:
1. **$r = 0$**: Take $(x, y, z) = (k, 0, 0)$, giving $n = k^2 + 0^2 - 0^2$ with all squares $\le n$.
2. **$r = 2m + 1$ odd** ($0 \le m < k$): Take $(x, y, z) = (k, m + 1, m)$, giving $n = k^2 + (m + 1)^2 - m^2$ with $m + 1 \le k$, so all three squares are $\le k^2 \le n \le n + 2\sqrt{n}$.
3. **$r = 2m$ even** ($1 \le m \le k$): Set $j = k - m$ (so $j + 1 \le k$) and take $(x, y, z) = (k + 1, j, j + 1)$. Then $(k + 1)^2 + j^2 - (j + 1)^2 = k^2 + 2(k - j) = k^2 + 2m = n$, while $j^2, (j + 1)^2 \le k^2 \le n$ and $(k + 1)^2 = k^2 + 2k + 1 \le (n - 2) + 2\sqrt{n} + 1 < n + 2\sqrt{n}$.

## Reproduction
- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

```bash
lake build Challenge Solution
```

## Attribution & AI Disclosure
Hong Haomiao (@dumbjack) directed the project, established the research selection criteria and maintains the repository. Gemini Neon generated and refined the Lean formalization. The proof was mechanically checked using Lean 4 and Mathlib. No independent human review of the mathematical proof is claimed.

## License
Apache-2.0 (see `LICENSE`).
