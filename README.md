# Erdos Problem 193 (Z^2 Case): Collinear Triples in Infinite Lattice Walks

A standalone Lean 4 / Mathlib formalization of `Erdos193.erdos_193_z2` from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/193.lean`),
proving the 1979 theorem of Joseph L. Gerver and L. Thomas Ramsey (for K = 3):

> Let `S` be a finite subset of `Z^2` and let `a : N -> Z^2` be an `S`-walk
> (`a (n + 1) - a n in S` for all `n`) whose range is infinite. Then the image of
> `a` in `Q^2` contains three distinct collinear points.

## Formalized Statement

```lean
theorem erdos_193_z2 :
    ∀ S : Set (Fin 2 → ℤ), S.Finite →
      ∀ a : ℕ → Fin 2 → ℤ, IsSWalk S a → (range a).Infinite →
      HasCollinearTriple ℚ (range (fun n ↦ (↑) ∘ a n : ℕ → Fin 2 → ℚ))
```

`Defs.lean` reproduces `IsSWalk` and `HasCollinearTriple` verbatim from
`FormalConjectures/ErdosProblems/193.lean`, and `Challenge.lean` and
`Solution.lean` both `public import Defs`.

## Proof Overview

The proof implements an elementary, trigonometry-free version of the Gerver-Ramsey
(1979) cone-escape argument over `Z`:

1. **Translation and loop erasure (`exists_inj_walk`):** Translate the walk so `b 0 = 0`.
   For any target length `N`, choose a point outside the `[-M*N, M*N]^2` box (where `M`
   bounds the step coordinates) and take a shortest `S`-walk to it within `range b`.
   Minimality guarantees injectivity and length `>= N`.
2. **Pure integer Dirichlet approximation (`dirichlet_int`):** Partition slopes in `[-1, 1]`
   into uniform intervals `[k / R, (k + 1) / R]` with `Q = 32 * M`, `R = Q^2`. By
   pigeonhole on `t * k mod R`, find `1 <= q <= Q` and `p` with `|q * k - p * R| <= Q`.
3. **Cone escape and boundary crossing (`escape_quadrant1`, `escape_any`):** Assuming no
   three walk points are collinear, at most `2` points lie on each parallel line
   `q * y - p * x = r`. Among `4 * j + 3` consecutive points starting at `z_j`, some `z_f`
   satisfies `|q * y_f - p * x_f| >= j + 1`, forcing `z_f` outside the cone `[k / R, (k + 1) / R]`.
   Discrete intermediate value gives a crossing index `j < t <= 5 * j + 2` close to one of
   the fixed grid boundary lines (`|R * y_t - m * x_t| <= 2 * R * M`).
4. **Exponential subsequence and final pigeonhole:** Iterating `L = 2 * |Lines| + 1` times
   from `t_0 = 1` with `N = 7^L` produces `L` distinct walk points landing on a finite set
   `Lines` of lattice lines, forcing 3 distinct points on a single line — contradiction.

## Verification

- **Toolchain:** Lean `v4.37.0-rc1` (`mathlib` commit `6ebcce37335bcb6bca64596e5d57bb3035648030`).
- **Build:** `lake build Defs Challenge Solution` succeeds with 0 errors and 0 warnings on `Defs` and `Solution`.
- **Axioms:** `#print axioms Erdos193.erdos_193_z2` reports only `[propext, Classical.choice, Quot.sound]`.
- **Palomar Comparator (3-kernel, sandboxed):** `judgement = accepted` across Lean default,
  `nanoda`, and `con-ron` (`14176` declarations verified).

## References

- J. L. Gerver and L. T. Ramsey, *On certain sequences of lattice points*, Pacific J. Math. 83(2) (1979), 357-363.
- `google-deepmind/formal-conjectures`: `FormalConjectures/ErdosProblems/193.lean`.
- [erdosproblems.com/193](https://www.erdosproblems.com/193).
