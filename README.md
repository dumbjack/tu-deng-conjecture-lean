# The Tu–Deng Conjecture (Lean 4)

A complete, sorry-free Lean 4 formalization of the **Tu–Deng Conjecture** (`TuDengConjecture.tu_deng_conjecture` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures), `FormalConjectures/Paper/TuDengConjecture.lean`), formalized by **Gemini Neon** and maintained by **Hong Haomiao (洪浩淼)** (`@dumbjack`).

## Theorem Statement

For every integer $k \ge 2$ and every nonzero residue $t \in \mathbb{Z}/(2^k - 1)\mathbb{Z}$,

$$
\left|\left\{(a, b) \in (\mathbb{Z}/(2^k - 1)\mathbb{Z})^2 : a + b = t \;\wedge\; w(a) + w(b) \le k - 1\right\}\right| \le 2^{k-1},
$$

where $w(n) = \sum \text{digits}_2(n)$ is the binary Hamming weight of the canonical representative $n \in \{0, 1, \dots, 2^k - 2\}$.

```lean
namespace TuDengConjecture

def binaryWeight (n : ℕ) : ℕ := (Nat.digits 2 n).sum

theorem tu_deng_conjecture (k : ℕ) (hk : 2 ≤ k) (t : ZMod (2 ^ k - 1)) (ht : t ≠ 0) :
    {p : ZMod (2 ^ k - 1) × ZMod (2 ^ k - 1) |
        p.1 + p.2 = t ∧ binaryWeight p.1.val + binaryWeight p.2.val ≤ k - 1}.ncard
      ≤ 2 ^ (k - 1)

end TuDengConjecture
```

## Proof Architecture

The formalization follows the 2026 proof of **Renzhang Liu, Hengyi Luo, and Tianyuan Xie** (*A Complete Proof for Tu-Deng Conjecture*, [arXiv:2608.05187v2](https://arxiv.org/html/2608.05187v2)), originally posed by **Ziran Tu and Yingpu Deng** (*Des. Codes Cryptogr.* **60**, 2011, 1–14):

1. **`TuDeng/Boundary.lean` (562 lines)** — Bivariate polynomial algebra $\mathbb{Z}[X, Y]$ (`AddMonoidAlgebra ℤ (ℕ × ℕ)`), directional boundaries $\partial_0(w), \partial_1(w)$ of principal subsequence ideals, boundary polynomials $B_0(w), B_1(w)$, the negative-excess evaluation functional $\Phi^-$, and the cross-boundary factorization $C(v) = B_1(0v) + B_0(v) = (I(v) + H'(v)) \cdot (X + Y - XY - 1) + \Lambda(v)$.
2. **`TuDeng/HalfPlane.lean` (842 lines)** — Lexicographic order on binary words, exact language characterization of $H'(v)$ and $I(v) + H'(v)$ (Section 5), the one-sided deletion injection on $L(v)$ (Section 6), and the half-plane bound $\Phi^-(C(v)) \le 1/2$.
3. **`TuDeng/CyclicCarry.lean` (969 lines)** — LSB-first fixed-length binary encodings, cyclic rotation by multiplication by $2$ in $\mathbb{Z}/(2^k - 1)\mathbb{Z}$, existence of a `10`-prefixed rotation for any $t \ne 0$, cyclic carry addition and carry-trace automaton, exact fiber counting over $\partial_1(0v)$ and $\partial_0(v)$, and the rotated Tu–Deng bound.
4. **`Solution.lean` (236 lines)** — Reduction of arbitrary $t \ne 0$ to a `10`-prefixed rotation via iterated multiplication by $2^{k-1} \equiv 2^{-1} \pmod{2^k - 1}$, closing `TuDengConjecture.tu_deng_conjecture`.
5. **`Challenge.lean` (38 lines)** — Standalone target statement matching `google-deepmind/formal-conjectures`.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution` — 0 errors, 0 warnings, 0 `sorry` in `Solution` and `TuDeng.*`
- **Axioms**: `#print axioms TuDengConjecture.tu_deng_conjecture` reports strictly `[propext, Classical.choice, Quot.sound]`
- **Statement equivalence**: `set_option pp.all true` comparison of `#print TuDengConjecture.binaryWeight` and `#check @TuDengConjecture.tu_deng_conjecture` between `Challenge` and `Solution` has **0 diff**

```bash
lake build Challenge Solution
```

## Attribution & License

- **Formalized by**: Gemini Neon
- **Author / Maintainer**: Hong Haomiao (洪浩淼) (`@dumbjack`)
- **Conjecture**: Z. Tu and Y. Deng (2011), *Des. Codes Cryptogr.* **60**, 1–14
- **Proof**: R. Liu, H. Luo, and T. Xie (2026), *A Complete Proof for Tu-Deng Conjecture*, arXiv:2608.05187v2
- **Problem Source**: [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/Paper/TuDengConjecture.lean`)
- **License**: Apache-2.0
