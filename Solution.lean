module

public import Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

open Set

namespace Erdos193

private lemma castQ_injective :
    Function.Injective (fun v : Fin 2 → ℤ => ((↑) ∘ v : Fin 2 → ℚ)) := by
  intro u v h
  ext i
  exact Int.cast_injective (congr_fun h i)

private lemma collinear_of_linear_eq {p q r : ℤ} (hpq : p ≠ 0 ∨ q ≠ 0)
    {x y z : Fin 2 → ℤ}
    (hx : p * x 0 + q * x 1 = r)
    (hy : p * y 0 + q * y 1 = r)
    (hz : p * z 0 + q * z 1 = r) :
    Collinear ℚ ({((↑) ∘ x : Fin 2 → ℚ), ((↑) ∘ y : Fin 2 → ℚ), ((↑) ∘ z : Fin 2 → ℚ)} : Set (Fin 2 → ℚ)) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  let dir : Fin 2 → ℚ := fun i => if i = 0 then -(q : ℚ) else (p : ℚ)
  refine ⟨((↑) ∘ x : Fin 2 → ℚ), dir, ?_⟩
  have hmem : ∀ u : Fin 2 → ℤ, p * u 0 + q * u 1 = r →
      ∃ t : ℚ, ((↑) ∘ u : Fin 2 → ℚ) = t • dir +ᵥ ((↑) ∘ x : Fin 2 → ℚ) := by
    intro u hu
    have hdiff_int : p * (u 0 - x 0) + q * (u 1 - x 1) = 0 := by linarith
    have hdiff : (p : ℚ) * ((u 0 : ℚ) - (x 0 : ℚ)) + (q : ℚ) * ((u 1 : ℚ) - (x 1 : ℚ)) = 0 := by
      exact_mod_cast hdiff_int
    rcases hpq with hp | hq
    · have hpq' : (p : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hp
      refine ⟨((u 1 : ℚ) - (x 1 : ℚ)) / (p : ℚ), ?_⟩
      ext i
      fin_cases i
      · simp [dir, vadd_eq_add]
        field_simp [hpq']
        linarith
      · simp [dir, vadd_eq_add]
        field_simp [hpq']
        linarith
    · have hqq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq
      refine ⟨-(((u 0 : ℚ) - (x 0 : ℚ)) / (q : ℚ)), ?_⟩
      ext i
      fin_cases i
      · simp [dir, vadd_eq_add]
        field_simp [hqq']
        linarith
      · simp [dir, vadd_eq_add]
        field_simp [hqq']
        linarith
  intro w hw
  simp only [mem_insert_iff, mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl
  · exact hmem x hx
  · exact hmem y hy
  · exact hmem z hz

private lemma exists_bound_of_finite {S : Set (Fin 2 → ℤ)} (hS : S.Finite) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ s ∈ S, |s 0| ≤ (M : ℤ) ∧ |s 1| ≤ (M : ℤ) := by
  classical
  let M : ℕ := hS.toFinset.sup (fun s => max (s 0).natAbs (s 1).natAbs) + 1
  refine ⟨M, by omega, ?_⟩
  intro s hs
  have hs' : s ∈ hS.toFinset := hS.mem_toFinset.mpr hs
  have hle : max (s 0).natAbs (s 1).natAbs ≤ hS.toFinset.sup (fun s => max (s 0).natAbs (s 1).natAbs) :=
    Finset.le_sup (f := fun s => max (s 0).natAbs (s 1).natAbs) hs'
  have h0 : (s 0).natAbs ≤ M := by omega
  have h1 : (s 1).natAbs ≤ M := by omega
  constructor
  · rw [← Int.natCast_natAbs]
    exact_mod_cast h0
  · rw [← Int.natCast_natAbs]
    exact_mod_cast h1

private lemma exists_outside_box {b : ℕ → Fin 2 → ℤ} (hinf : (range b).Infinite) (B : ℤ) :
    ∃ m : ℕ, B < |b m 0| ∨ B < |b m 1| := by
  have hbox_fin : ({v : Fin 2 → ℤ | |v 0| ≤ B ∧ |v 1| ≤ B}).Finite := by
    have hsub : {v : Fin 2 → ℤ | |v 0| ≤ B ∧ |v 1| ≤ B} ⊆
        Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (-B) B) := by
      intro v hv i _
      fin_cases i
      · exact abs_le.mp hv.1
      · exact abs_le.mp hv.2
    exact (Set.Finite.pi fun _ => Set.finite_Icc (-B) B).subset hsub
  have hne : (range b \ {v : Fin 2 → ℤ | |v 0| ≤ B ∧ |v 1| ≤ B}).Nonempty :=
    (hinf.sdiff hbox_fin).nonempty
  rcases hne with ⟨v, ⟨m, rfl⟩, hv⟩
  change ¬(|b m 0| ≤ B ∧ |b m 1| ≤ B) at hv
  simp only [not_and_or, not_le] at hv
  exact ⟨m, hv⟩

private lemma exists_inj_walk {S : Set (Fin 2 → ℤ)} {M : ℕ} (hM : 1 ≤ M)
    (hSM : ∀ s ∈ S, |s 0| ≤ (M : ℤ) ∧ |s 1| ≤ (M : ℤ))
    {b : ℕ → Fin 2 → ℤ} (hb : IsSWalk S b) (hinf : (range b).Infinite) (hb0 : b 0 = 0)
    (N : ℕ) :
    ∃ z : Fin (N + 1) → Fin 2 → ℤ,
      z 0 = 0 ∧
      Function.Injective z ∧
      (∀ i, z i ∈ range b) ∧
      (∀ i : Fin N, |z i.succ 0 - z i.castSucc 0| ≤ (M : ℤ) ∧ |z i.succ 1 - z i.castSucc 1| ≤ (M : ℤ)) ∧
      (∀ i : Fin (N + 1), |z i 0| ≤ (M : ℤ) * (i.1 : ℤ) ∧ |z i 1| ≤ (M : ℤ) * (i.1 : ℤ)) := by
  classical
  rcases exists_outside_box hinf ((M : ℤ) * (N : ℤ)) with ⟨m, hm⟩
  let P : ℕ → Prop := fun L =>
    ∃ w : Fin (L + 1) → Fin 2 → ℤ,
      w 0 = 0 ∧ w (Fin.last L) = b m ∧
      (∀ i : Fin L, w i.succ - w i.castSucc ∈ S) ∧
      (∀ i, w i ∈ range b)
  have hPm : P m := by
    refine ⟨fun i => b i.1, hb0, rfl, ?_, fun i => ⟨i.1, rfl⟩⟩
    intro i
    exact hb i.1
  let L := Nat.find ⟨m, hPm⟩
  rcases Nat.find_spec ⟨m, hPm⟩ with ⟨w, hw0, hwm, hwS, hwb⟩
  have hwinj_lt : ∀ i j : Fin (L + 1), i.1 < j.1 → w i ≠ w j := by
    intro i j hlt hij
    have hiL : i.1 < L := by omega
    have hjL : j.1 ≤ L := by omega
    let d := j.1 - i.1
    have hd : 0 < d := by omega
    have hL'lt : L - d < L := Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) hiL) hd
    let w' : Fin (L - d + 1) → Fin 2 → ℤ := fun k =>
      if hk : k.1 ≤ i.1 then w ⟨k.1, by omega⟩ else w ⟨k.1 + d, by omega⟩
    have hPL' : P (L - d) := by
      refine ⟨w', ?_, ?_, ?_, ?_⟩
      · simp only [w', Fin.val_zero, Nat.zero_le, ↓reduceDIte]
        exact hw0
      · by_cases hlast : L - d ≤ i.1
        · have heqi : (⟨L - d, by omega⟩ : Fin (L + 1)) = i := Fin.ext (by simp [d] at hlast ⊢; omega)
          have heqj : j = Fin.last L := Fin.ext (by simp [d] at hlast ⊢; omega)
          simp only [w', Fin.val_last, hlast, ↓reduceDIte, heqi]
          rw [hij, heqj, hwm]
        · simp only [w', Fin.val_last, hlast, ↓reduceDIte]
          have heq : (⟨L - d + d, by omega⟩ : Fin (L + 1)) = Fin.last L := Fin.ext (by simp; omega)
          rw [heq]
          exact hwm
      · intro k
        by_cases hk1 : k.1 + 1 ≤ i.1
        · have hk0 : k.1 ≤ i.1 := by omega
          simp only [w', Fin.val_succ, Fin.val_castSucc, hk1, hk0, ↓reduceDIte]
          exact hwS ⟨k.1, by omega⟩
        · by_cases hk0 : k.1 ≤ i.1
          · have hkeq : k.1 = i.1 := by omega
            simp only [w', Fin.val_succ, Fin.val_castSucc, hk1, hk0, ↓reduceDIte]
            have h_eq : w ⟨k.1 + 1 + d, by omega⟩ - w ⟨k.1, by omega⟩ =
                w (⟨j.1, by omega⟩ : Fin L).succ - w (⟨j.1, by omega⟩ : Fin L).castSucc := by
              have h1 : (⟨k.1 + 1 + d, by omega⟩ : Fin (L + 1)) = (⟨j.1, by omega⟩ : Fin L).succ := by
                ext; simp [d]; omega
              have h2 : w ⟨k.1, by omega⟩ = w (⟨j.1, by omega⟩ : Fin L).castSucc := by
                have hki : (⟨k.1, by omega⟩ : Fin (L + 1)) = i := Fin.ext hkeq
                rw [hki, hij]; rfl
              rw [h1, h2]
            rw [h_eq]
            exact hwS ⟨j.1, by omega⟩
          · simp only [w', Fin.val_succ, Fin.val_castSucc, hk1, hk0, ↓reduceDIte]
            have h1 : (⟨k.1 + 1 + d, by omega⟩ : Fin (L + 1)) = (⟨k.1 + d, by omega⟩ : Fin L).succ := by
              ext; simp; omega
            have h2 : (⟨k.1 + d, by omega⟩ : Fin (L + 1)) = (⟨k.1 + d, by omega⟩ : Fin L).castSucc := rfl
            rw [h1, h2]
            exact hwS ⟨k.1 + d, by omega⟩
      · intro k
        simp only [w']
        split_ifs <;> exact hwb _
    exact Nat.find_min ⟨m, hPm⟩ hL'lt hPL'
  have hwinj : Function.Injective w := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hwinj_lt i j hlt hij
    · exact hwinj_lt j i hgt hij.symm
  have hw_bound : ∀ k : ℕ, (hk : k ≤ L) →
      |w ⟨k, by omega⟩ 0| ≤ (M : ℤ) * (k : ℤ) ∧ |w ⟨k, by omega⟩ 1| ≤ (M : ℤ) * (k : ℤ) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : (⟨0, by omega⟩ : Fin (L + 1)) = 0 := rfl
      rw [h0, hw0]
      simp
    | succ k ih =>
      intro hk
      have ihk := ih (by omega)
      have hstep := hSM _ (hwS ⟨k, by omega⟩)
      have h0 : w ⟨k + 1, by omega⟩ 0 = (w ⟨k + 1, by omega⟩ - w ⟨k, by omega⟩) 0 + w ⟨k, by omega⟩ 0 := by
        simp
      have h1 : w ⟨k + 1, by omega⟩ 1 = (w ⟨k + 1, by omega⟩ - w ⟨k, by omega⟩) 1 + w ⟨k, by omega⟩ 1 := by
        simp
      have hs0 : |(w ⟨k + 1, by omega⟩ - w ⟨k, by omega⟩) 0| ≤ (M : ℤ) := hstep.1
      have hs1 : |(w ⟨k + 1, by omega⟩ - w ⟨k, by omega⟩) 1| ≤ (M : ℤ) := hstep.2
      constructor
      · calc |w ⟨k + 1, by omega⟩ 0|
            = |(w ⟨k + 1, by omega⟩ - w ⟨k, by omega⟩) 0 + w ⟨k, by omega⟩ 0| := by rw [h0]
          _ ≤ |(w ⟨k + 1, by omega⟩ - w ⟨k, by omega⟩) 0| + |w ⟨k, by omega⟩ 0| := abs_add_le _ _
          _ ≤ (M : ℤ) + (M : ℤ) * (k : ℤ) := by linarith [ihk.1]
          _ = (M : ℤ) * ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      · calc |w ⟨k + 1, by omega⟩ 1|
            = |(w ⟨k + 1, by omega⟩ - w ⟨k, by omega⟩) 1 + w ⟨k, by omega⟩ 1| := by rw [h1]
          _ ≤ |(w ⟨k + 1, by omega⟩ - w ⟨k, by omega⟩) 1| + |w ⟨k, by omega⟩ 1| := abs_add_le _ _
          _ ≤ (M : ℤ) + (M : ℤ) * (k : ℤ) := by linarith [ihk.2]
          _ = (M : ℤ) * ((k + 1 : ℕ) : ℤ) := by push_cast; ring
  have hNL : N ≤ L := by
    have hLbound := hw_bound L (le_refl L)
    have heq : (⟨L, by omega⟩ : Fin (L + 1)) = Fin.last L := rfl
    rw [heq, hwm] at hLbound
    have hlt : (M : ℤ) * (N : ℤ) < (M : ℤ) * (L : ℤ) := by
      rcases hm with hm0 | hm1 <;> linarith [hLbound.1, hLbound.2]
    have hMpos : (0 : ℤ) < (M : ℤ) := by omega
    have hNLz : (N : ℤ) < (L : ℤ) := (mul_lt_mul_iff_right₀ hMpos).mp hlt
    omega
  let z : Fin (N + 1) → Fin 2 → ℤ := fun i => w ⟨i.1, by omega⟩
  refine ⟨z, ?_, ?_, ?_, ?_, ?_⟩
  · exact hw0
  · intro i j hij
    have := hwinj hij
    exact Fin.ext (by simpa using congr_arg Fin.val this)
  · intro i
    exact hwb ⟨i.1, by omega⟩
  · intro i
    exact hSM _ (hwS ⟨i.1, by omega⟩)
  · intro i
    exact hw_bound i.1 (by omega)

private lemma dirichlet_int (Q : ℕ) (hQ : 1 ≤ Q) (k : ℤ) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ ∃ p : ℤ, |(q : ℤ) * k - p * ((Q : ℤ) * Q)| ≤ (Q : ℤ) := by
  let R : ℤ := (Q : ℤ) * Q
  have hQpos : (0 : ℤ) < Q := by omega
  have hRpos : (0 : ℤ) < R := by positivity
  let f : Fin (Q + 1) → Fin Q := fun t =>
    ⟨(((t.1 : ℤ) * k % R) / (Q : ℤ)).toNat, by
      have hmod_nonneg : 0 ≤ (t.1 : ℤ) * k % R := Int.emod_nonneg _ (ne_of_gt hRpos)
      have hmod_lt : (t.1 : ℤ) * k % R < R := Int.emod_lt_of_pos _ hRpos
      have hdiv_nonneg : 0 ≤ ((t.1 : ℤ) * k % R) / (Q : ℤ) := Int.ediv_nonneg hmod_nonneg (le_of_lt hQpos)
      have hdiv_lt : ((t.1 : ℤ) * k % R) / (Q : ℤ) < (Q : ℤ) := by
        rw [Int.ediv_lt_iff_lt_mul hQpos]
        simpa [R] using hmod_lt
      omega⟩
  have hcard : Fintype.card (Fin Q) < Fintype.card (Fin (Q + 1)) := by simp
  rcases Fintype.exists_ne_map_eq_of_card_lt f hcard with ⟨t1, t2, hne, hfeq⟩
  suffices ∀ a b : Fin (Q + 1), a.1 < b.1 → f a = f b →
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ ∃ p : ℤ, |(q : ℤ) * k - p * R| ≤ (Q : ℤ) by
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact this t1 t2 hlt hfeq
    · exact this t2 t1 hgt hfeq.symm
  intro t1 t2 hlt hfeq
  let q : ℕ := t2.1 - t1.1
  have hq1 : 1 ≤ q := by omega
  have hqQ : q ≤ Q := by omega
  let m1 : ℤ := (t1.1 : ℤ) * k / R
  let m2 : ℤ := (t2.1 : ℤ) * k / R
  let r1 : ℤ := (t1.1 : ℤ) * k % R
  let r2 : ℤ := (t2.1 : ℤ) * k % R
  have hr1_nonneg : 0 ≤ r1 := Int.emod_nonneg _ (ne_of_gt hRpos)
  have hr2_nonneg : 0 ≤ r2 := Int.emod_nonneg _ (ne_of_gt hRpos)
  have hd1_nonneg : 0 ≤ r1 / (Q : ℤ) := Int.ediv_nonneg hr1_nonneg (le_of_lt hQpos)
  have hd2_nonneg : 0 ≤ r2 / (Q : ℤ) := Int.ediv_nonneg hr2_nonneg (le_of_lt hQpos)
  have hval : (r1 / (Q : ℤ)).toNat = (r2 / (Q : ℤ)).toNat := congr_arg Fin.val hfeq
  have hdeq : r1 / (Q : ℤ) = r2 / (Q : ℤ) := by omega
  have hrm1 : r1 = (Q : ℤ) * (r1 / (Q : ℤ)) + r1 % (Q : ℤ) := by
    have := Int.emod_add_mul_ediv r1 Q; linarith
  have hrm2 : r2 = (Q : ℤ) * (r2 / (Q : ℤ)) + r2 % (Q : ℤ) := by
    have := Int.emod_add_mul_ediv r2 Q; linarith
  have hmod1_nn : 0 ≤ r1 % (Q : ℤ) := Int.emod_nonneg _ (ne_of_gt hQpos)
  have hmod1_lt : r1 % (Q : ℤ) < (Q : ℤ) := Int.emod_lt_of_pos _ hQpos
  have hmod2_nn : 0 ≤ r2 % (Q : ℤ) := Int.emod_nonneg _ (ne_of_gt hQpos)
  have hmod2_lt : r2 % (Q : ℤ) < (Q : ℤ) := Int.emod_lt_of_pos _ hQpos
  have hdiff_r : |r2 - r1| ≤ (Q : ℤ) := by
    rw [hdeq] at hrm1
    rw [abs_le]
    constructor <;> linarith
  have heq1 : R * m1 + r1 = (t1.1 : ℤ) * k := by
    have := Int.emod_add_mul_ediv ((t1.1 : ℤ) * k) R; linarith
  have heq2 : R * m2 + r2 = (t2.1 : ℤ) * k := by
    have := Int.emod_add_mul_ediv ((t2.1 : ℤ) * k) R; linarith
  refine ⟨q, hq1, hqQ, m2 - m1, ?_⟩
  have hqcast : (q : ℤ) = (t2.1 : ℤ) - (t1.1 : ℤ) := by omega
  have hident : (q : ℤ) * k - (m2 - m1) * R = r2 - r1 := by
    rw [hqcast]
    linarith
  rw [hident]
  exact hdiff_r

private lemma discrete_ivt {P : ℕ → Prop} [DecidablePred P] {j f : ℕ}
    (hjf : j ≤ f) (hj : P j) (hf : ¬ P f) :
    ∃ u, j ≤ u ∧ u < f ∧ P u ∧ ¬ P (u + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjf
  induction d with
  | zero => exact absurd hj hf
  | succ d ih =>
    by_cases hmid : P (j + d)
    · exact ⟨j + d, by omega, by omega, hmid, hf⟩
    · rcases ih (by omega) hmid with ⟨u, hu1, hu2, huP, huNP⟩
      exact ⟨u, hu1, by omega, huP, huNP⟩

private lemma escape_quadrant1 {M N : ℕ} (hM : 1 ≤ M)
    {z : Fin (N + 1) → Fin 2 → ℤ}
    (hstep : ∀ i : Fin N, |z i.succ 0 - z i.castSucc 0| ≤ (M : ℤ) ∧ |z i.succ 1 - z i.castSucc 1| ≤ (M : ℤ))
    (hbound : ∀ i : Fin (N + 1), |z i 0| ≤ (M : ℤ) * (i.1 : ℤ) ∧ |z i 1| ≤ (M : ℤ) * (i.1 : ℤ))
    (hnocol : ∀ p q r : ℤ, (p ≠ 0 ∨ q ≠ 0) →
      (Finset.univ.filter (fun i : Fin (N + 1) => p * z i 0 + q * z i 1 = r)).card ≤ 2)
    {j : ℕ} (hj1 : 1 ≤ j) (hjN : 5 * j + 2 ≤ N)
    (hx : 0 < z ⟨j, by omega⟩ 0) (hy : |z ⟨j, by omega⟩ 1| ≤ z ⟨j, by omega⟩ 0) :
    let Q : ℕ := 32 * M
    let R : ℤ := (Q : ℤ) * Q
    ∃ t : Fin (N + 1), j < t.1 ∧ t.1 ≤ 5 * j + 2 ∧
      ∃ m : ℤ, -R ≤ m ∧ m ≤ R ∧
        |R * z t 1 - m * z t 0| ≤ 2 * R * (M : ℤ) := by
  classical
  intro Q R
  have hQ1 : 1 ≤ Q := by omega
  have hQpos : (0 : ℤ) < Q := by omega
  have hRpos : (0 : ℤ) < R := by positivity
  let xj := z ⟨j, by omega⟩ 0
  let yj := z ⟨j, by omega⟩ 1
  have hxk : ∃ k : ℤ, -R ≤ k ∧ k ≤ R - 1 ∧ k * xj ≤ R * yj ∧ R * yj ≤ (k + 1) * xj := by
    by_cases heq : yj = xj
    · refine ⟨R - 1, by omega, le_refl _, ?_, ?_⟩
      · rw [heq]; exact mul_le_mul_of_nonneg_right (by omega) (le_of_lt hx)
      · rw [heq]; ring_nf; exact le_rfl
    · have hylt : yj < xj := by
        have := (abs_le.mp hy).2
        omega
      have hyle : -xj ≤ yj := (abs_le.mp hy).1
      let k : ℤ := (R * yj) / xj
      refine ⟨k, ?_, ?_, ?_, ?_⟩
      · rw [Int.le_ediv_iff_mul_le hx]
        have := mul_le_mul_of_nonneg_left hyle (le_of_lt hRpos)
        linarith
      · have hltR : k < R := by
          rw [Int.ediv_lt_iff_lt_mul hx]
          exact mul_lt_mul_of_pos_left hylt hRpos
        omega
      · exact Int.ediv_mul_le (R * yj) (ne_of_gt hx)
      · have hlt : R * yj < (k + 1) * xj := by
          have hrem : R * yj = xj * k + (R * yj) % xj := by
            have := Int.emod_add_mul_ediv (R * yj) xj; linarith
          have hmlt : (R * yj) % xj < xj := Int.emod_lt_of_pos _ hx
          linarith
        linarith
  rcases hxk with ⟨k, hk_lo, hk_hi, hcone_j1, hcone_j2⟩
  rcases dirichlet_int Q hQ1 k with ⟨q, hq1, hqQ, p, hdir⟩
  let P : ℕ := j + 1
  have hf_exists : ∃ f : Fin (N + 1), j ≤ f.1 ∧ f.1 ≤ 5 * j + 2 ∧
      (P : ℤ) ≤ |(q : ℤ) * z f 1 - p * z f 0| := by
    by_contra hno
    push Not at hno
    let I : Finset (Fin (N + 1)) := Finset.univ.filter (fun i : Fin (N + 1) => j ≤ i.1 ∧ i.1 ≤ 5 * j + 2)
    let Rs : Finset ℤ := Finset.Icc (-((P : ℤ) - 1)) ((P : ℤ) - 1)
    have hmaps : ∀ i ∈ I, (-p) * z i 0 + (q : ℤ) * z i 1 ∈ Rs := by
      intro i hi
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hlt := hno i hi.1 hi.2
      have hval : (-p) * z i 0 + (q : ℤ) * z i 1 = (q : ℤ) * z i 1 - p * z i 0 := by ring
      rw [hval, Finset.mem_Icc]
      have habs := abs_lt.mp hlt
      omega
    have hcard_le : I.card ≤ Rs.card * 2 := by
      have h1 := Finset.card_le_mul_card_image (s := I) (f := fun i => (-p) * z i 0 + (q : ℤ) * z i 1) (n := 2)
        (fun r _ => by
          have hsub : I.filter (fun i => (-p) * z i 0 + (q : ℤ) * z i 1 = r) ⊆
              Finset.univ.filter (fun i : Fin (N + 1) => (-p) * z i 0 + (q : ℤ) * z i 1 = r) := by
            intro x hx; simp_all
          exact (Finset.card_le_card hsub).trans (hnocol (-p) (q : ℤ) r (Or.inr (by omega))))
      have himg : (I.image (fun i => (-p) * z i 0 + (q : ℤ) * z i 1)) ⊆ Rs := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨i, hi, rfl⟩
        exact hmaps i hi
      have h2 := Finset.card_le_card himg
      omega
    have hIcard : I.card = 4 * j + 3 := by
      have hbij : I = (Finset.Icc j (5 * j + 2)).attach.image (fun x => (⟨x.1, by
          have := (Finset.mem_Icc.mp x.2).2; omega⟩ : Fin (N + 1))) := by
        ext i
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Icc]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨i.1, ⟨h1, h2⟩, Fin.ext rfl⟩
        · rintro ⟨a, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
      rw [hbij, Finset.card_image_of_injective]
      · rw [Finset.card_attach, Nat.card_Icc]; omega
      · intro a b hab; exact Subtype.ext (by simpa using congr_arg Fin.val hab)
    have hRscard : Rs.card = 2 * j + 1 := by
      simp only [Rs, Int.card_Icc, P]
      omega
    omega
  rcases hf_exists with ⟨f, hjf, hfN, hf_far⟩
  let InCone : ℕ → Prop := fun u =>
    if hu : u ≤ N then
      k * z ⟨u, by omega⟩ 0 ≤ R * z ⟨u, by omega⟩ 1 ∧
      R * z ⟨u, by omega⟩ 1 ≤ (k + 1) * z ⟨u, by omega⟩ 0
    else False
  have hIn_j : InCone j := by
    simp only [InCone, show j ≤ N by omega, ↓reduceDIte]
    exact ⟨hcone_j1, hcone_j2⟩
  have hOut_f : ¬ InCone f.1 := by
    intro hIn_f
    simp only [InCone, show f.1 ≤ N by omega, ↓reduceDIte] at hIn_f
    rcases hIn_f with ⟨hf1, hf2⟩
    let xf := z f 0
    let yf := z f 1
    have hxf_nn : 0 ≤ xf := by linarith
    have hdir_lo : -(Q : ℤ) ≤ (q : ℤ) * k - p * R := (abs_le.mp hdir).1
    have hdir_hi : (q : ℤ) * k - p * R ≤ (Q : ℤ) := (abs_le.mp hdir).2
    have hmul1 : (q : ℤ) * (k * xf) ≤ (q : ℤ) * (R * yf) :=
      mul_le_mul_of_nonneg_left hf1 (by omega)
    have hmul2 : (q : ℤ) * (R * yf) ≤ (q : ℤ) * ((k + 1) * xf) :=
      mul_le_mul_of_nonneg_left hf2 (by omega)
    have hdir_lo_x : -(Q : ℤ) * xf ≤ ((q : ℤ) * k - p * R) * xf := mul_le_mul_of_nonneg_right hdir_lo hxf_nn
    have hdir_hi_x : ((q : ℤ) * k - p * R) * xf ≤ (Q : ℤ) * xf := mul_le_mul_of_nonneg_right hdir_hi hxf_nn
    have hq_x : (q : ℤ) * xf ≤ (Q : ℤ) * xf := mul_le_mul_of_nonneg_right (by omega) hxf_nn
    have hR_lo : -(Q : ℤ) * xf ≤ R * ((q : ℤ) * yf - p * xf) := by linarith
    have hR_hi : R * ((q : ℤ) * yf - p * xf) ≤ 2 * (Q : ℤ) * xf := by linarith
    have hQxf_nn : 0 ≤ (Q : ℤ) * xf := mul_nonneg (le_of_lt hQpos) hxf_nn
    have hR_abs : R * |(q : ℤ) * yf - p * xf| ≤ 2 * (Q : ℤ) * xf := by
      rw [← abs_of_pos hRpos, ← abs_mul, abs_le]
      constructor <;> linarith
    have hQ_abs : (Q : ℤ) * |(q : ℤ) * yf - p * xf| ≤ 2 * xf := by
      have : (Q : ℤ) * ((Q : ℤ) * |(q : ℤ) * yf - p * xf|) ≤ (Q : ℤ) * (2 * xf) := by
        have hreq : R * |(q : ℤ) * yf - p * xf| = (Q : ℤ) * ((Q : ℤ) * |(q : ℤ) * yf - p * xf|) := by
          dsimp [R]; ring
        linarith
      exact le_of_mul_le_mul_left this hQpos
    have hxf_bound : xf ≤ (M : ℤ) * (f.1 : ℤ) := by
      have hb := (hbound f).1
      exact (abs_le.mp hb).2
    have hxf_P : xf ≤ 6 * (M : ℤ) * (P : ℤ) := by
      have hfP : (f.1 : ℤ) ≤ 6 * (P : ℤ) := by omega
      have hMf := mul_le_mul_of_nonneg_left hfP (by omega : (0 : ℤ) ≤ (M : ℤ))
      linarith
    have hQ_ge : (Q : ℤ) * (P : ℤ) ≤ (Q : ℤ) * |(q : ℤ) * yf - p * xf| :=
      mul_le_mul_of_nonneg_left hf_far (le_of_lt hQpos)
    have hQP : (Q : ℤ) * (P : ℤ) = 32 * (M : ℤ) * (P : ℤ) := by simp [Q]
    have hMP_pos : (0 : ℤ) < (M : ℤ) * (P : ℤ) := by positivity
    linarith
  rcases discrete_ivt hjf hIn_j hOut_f with ⟨u, hju, huf, hIn_u, hOut_u1⟩
  have huN : u < N := by omega
  have hu1N : u + 1 ≤ N := by omega
  simp only [InCone, show u ≤ N by omega, ↓reduceDIte] at hIn_u
  simp only [InCone, hu1N, ↓reduceDIte, not_and_or, not_le] at hOut_u1
  have hst := hstep ⟨u, huN⟩
  have hdx : |z ⟨u + 1, by omega⟩ 0 - z ⟨u, by omega⟩ 0| ≤ (M : ℤ) := hst.1
  have hdy : |z ⟨u + 1, by omega⟩ 1 - z ⟨u, by omega⟩ 1| ≤ (M : ℤ) := hst.2
  have hdx_lo : -(M : ℤ) ≤ z ⟨u + 1, by omega⟩ 0 - z ⟨u, by omega⟩ 0 := (abs_le.mp hdx).1
  have hdx_hi : z ⟨u + 1, by omega⟩ 0 - z ⟨u, by omega⟩ 0 ≤ (M : ℤ) := (abs_le.mp hdx).2
  have hdy_lo : -(M : ℤ) ≤ z ⟨u + 1, by omega⟩ 1 - z ⟨u, by omega⟩ 1 := (abs_le.mp hdy).1
  have hdy_hi : z ⟨u + 1, by omega⟩ 1 - z ⟨u, by omega⟩ 1 ≤ (M : ℤ) := (abs_le.mp hdy).2
  refine ⟨⟨u + 1, by omega⟩, by simp; omega, by simp; omega, ?_⟩
  rcases hOut_u1 with hlt1 | hlt2
  · refine ⟨k, hk_lo, by omega, ?_⟩
    have hdiff : |(R * z ⟨u + 1, by omega⟩ 1 - k * z ⟨u + 1, by omega⟩ 0) -
        (R * z ⟨u, by omega⟩ 1 - k * z ⟨u, by omega⟩ 0)| ≤ 2 * R * (M : ℤ) := by
      have hrew : (R * z ⟨u + 1, by omega⟩ 1 - k * z ⟨u + 1, by omega⟩ 0) -
          (R * z ⟨u, by omega⟩ 1 - k * z ⟨u, by omega⟩ 0) =
          R * (z ⟨u + 1, by omega⟩ 1 - z ⟨u, by omega⟩ 1) -
          k * (z ⟨u + 1, by omega⟩ 0 - z ⟨u, by omega⟩ 0) := by ring
      rw [hrew]
      have hRdy : |R * (z ⟨u + 1, by omega⟩ 1 - z ⟨u, by omega⟩ 1)| ≤ R * (M : ℤ) := by
        rw [abs_mul, abs_of_pos hRpos]; exact mul_le_mul_of_nonneg_left hdy (le_of_lt hRpos)
      have hkdx : |k * (z ⟨u + 1, by omega⟩ 0 - z ⟨u, by omega⟩ 0)| ≤ R * (M : ℤ) := by
        rw [abs_mul]; exact mul_le_mul (abs_le.mpr ⟨hk_lo, by omega⟩) hdx (abs_nonneg _) (le_of_lt hRpos)
      have := abs_sub (R * (z ⟨u + 1, by omega⟩ 1 - z ⟨u, by omega⟩ 1)) (k * (z ⟨u + 1, by omega⟩ 0 - z ⟨u, by omega⟩ 0))
      linarith
    have h1 := (abs_le.mp hdiff).1
    rw [abs_le]
    constructor <;> linarith
  · refine ⟨k + 1, by omega, by omega, ?_⟩
    have hdiff : |(R * z ⟨u + 1, by omega⟩ 1 - (k + 1) * z ⟨u + 1, by omega⟩ 0) -
        (R * z ⟨u, by omega⟩ 1 - (k + 1) * z ⟨u, by omega⟩ 0)| ≤ 2 * R * (M : ℤ) := by
      have hrew : (R * z ⟨u + 1, by omega⟩ 1 - (k + 1) * z ⟨u + 1, by omega⟩ 0) -
          (R * z ⟨u, by omega⟩ 1 - (k + 1) * z ⟨u, by omega⟩ 0) =
          R * (z ⟨u + 1, by omega⟩ 1 - z ⟨u, by omega⟩ 1) -
          (k + 1) * (z ⟨u + 1, by omega⟩ 0 - z ⟨u, by omega⟩ 0) := by ring
      rw [hrew]
      have hRdy : |R * (z ⟨u + 1, by omega⟩ 1 - z ⟨u, by omega⟩ 1)| ≤ R * (M : ℤ) := by
        rw [abs_mul, abs_of_pos hRpos]; exact mul_le_mul_of_nonneg_left hdy (le_of_lt hRpos)
      have hkdx : |(k + 1) * (z ⟨u + 1, by omega⟩ 0 - z ⟨u, by omega⟩ 0)| ≤ R * (M : ℤ) := by
        rw [abs_mul]; exact mul_le_mul (abs_le.mpr ⟨by omega, by omega⟩) hdx (abs_nonneg _) (le_of_lt hRpos)
      have := abs_sub (R * (z ⟨u + 1, by omega⟩ 1 - z ⟨u, by omega⟩ 1)) ((k + 1) * (z ⟨u + 1, by omega⟩ 0 - z ⟨u, by omega⟩ 0))
      linarith
    have h2 := (abs_le.mp hdiff).2
    rw [abs_le]
    constructor <;> linarith

private def OnLine (R : ℤ) (v : Fin 2 → ℤ) (l : Fin 2 × ℤ × ℤ) : Prop :=
  if l.1 = 0 then (-l.2.1) * v 0 + R * v 1 = l.2.2
  else R * v 0 + (-l.2.1) * v 1 = l.2.2

private lemma escape_any {M N : ℕ} (hM : 1 ≤ M)
    {z : Fin (N + 1) → Fin 2 → ℤ}
    (hz0 : z 0 = 0) (hzinj : Function.Injective z)
    (hstep : ∀ i : Fin N, |z i.succ 0 - z i.castSucc 0| ≤ (M : ℤ) ∧ |z i.succ 1 - z i.castSucc 1| ≤ (M : ℤ))
    (hbound : ∀ i : Fin (N + 1), |z i 0| ≤ (M : ℤ) * (i.1 : ℤ) ∧ |z i 1| ≤ (M : ℤ) * (i.1 : ℤ))
    (hnocol : ∀ p q r : ℤ, (p ≠ 0 ∨ q ≠ 0) →
      (Finset.univ.filter (fun i : Fin (N + 1) => p * z i 0 + q * z i 1 = r)).card ≤ 2)
    {j : ℕ} (hj1 : 1 ≤ j) (hjN : 5 * j + 2 ≤ N) :
    let Q : ℕ := 32 * M
    let R : ℤ := (Q : ℤ) * Q
    ∃ t : Fin (N + 1), j < t.1 ∧ t.1 ≤ 5 * j + 2 ∧
      ∃ l : Fin 2 × ℤ × ℤ,
        (-R ≤ l.2.1 ∧ l.2.1 ≤ R) ∧
        (-(2 * R * (M : ℤ)) ≤ l.2.2 ∧ l.2.2 ≤ 2 * R * (M : ℤ)) ∧
        OnLine R (z t) l := by
  intro Q R
  have hne0 : z ⟨j, by omega⟩ ≠ 0 := by
    intro heq
    have h0 : (⟨j, by omega⟩ : Fin (N + 1)) = 0 := hzinj (heq.trans hz0.symm)
    have : j = 0 := congr_arg Fin.val h0
    omega
  have hcoord : z ⟨j, by omega⟩ 0 ≠ 0 ∨ z ⟨j, by omega⟩ 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hne0
    ext i; fin_cases i <;> simp [h]
  by_cases hxy : |z ⟨j, by omega⟩ 1| ≤ |z ⟨j, by omega⟩ 0|
  · have hx0 : z ⟨j, by omega⟩ 0 ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hxy
      have h1 : z ⟨j, by omega⟩ 1 = 0 := abs_nonpos_iff.mp hxy
      rcases hcoord with h | h <;> exact h (by assumption)
    rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
    · let z' : Fin (N + 1) → Fin 2 → ℤ := fun i => -z i
      have hstep' : ∀ i : Fin N, |z' i.succ 0 - z' i.castSucc 0| ≤ (M : ℤ) ∧ |z' i.succ 1 - z' i.castSucc 1| ≤ (M : ℤ) := by
        intro i
        have hs := hstep i
        refine ⟨?_, ?_⟩
        · have hr : z' i.succ 0 - z' i.castSucc 0 = -(z i.succ 0 - z i.castSucc 0) := by simp [z']; ring
          rw [hr, abs_neg]; exact hs.1
        · have hr : z' i.succ 1 - z' i.castSucc 1 = -(z i.succ 1 - z i.castSucc 1) := by simp [z']; ring
          rw [hr, abs_neg]; exact hs.2
      have hbound' : ∀ i : Fin (N + 1), |z' i 0| ≤ (M : ℤ) * (i.1 : ℤ) ∧ |z' i 1| ≤ (M : ℤ) * (i.1 : ℤ) := by
        intro i; simpa [z'] using hbound i
      have hnocol' : ∀ p q r : ℤ, (p ≠ 0 ∨ q ≠ 0) →
          (Finset.univ.filter (fun i : Fin (N + 1) => p * z' i 0 + q * z' i 1 = r)).card ≤ 2 := by
        intro p q r hpq
        have heq : Finset.univ.filter (fun i : Fin (N + 1) => p * z' i 0 + q * z' i 1 = r) =
            Finset.univ.filter (fun i : Fin (N + 1) => (-p) * z i 0 + (-q) * z i 1 = r) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, z', Pi.neg_apply]; constructor <;> intro h <;> linarith
        rw [heq]
        exact hnocol (-p) (-q) r (by rcases hpq with h | h; exact Or.inl (neg_ne_zero.mpr h); exact Or.inr (neg_ne_zero.mpr h))
      have hx' : 0 < z' ⟨j, by omega⟩ 0 := by simp [z']; omega
      have hy' : |z' ⟨j, by omega⟩ 1| ≤ z' ⟨j, by omega⟩ 0 := by
        simp only [z', Pi.neg_apply, abs_neg]
        rw [abs_of_neg hxneg] at hxy
        exact hxy
      rcases escape_quadrant1 hM hstep' hbound' hnocol' hj1 hjN hx' hy' with ⟨t, ht1, ht2, m, hm1, hm2, habs⟩
      have habs' : |(-m) * z t 0 + R * z t 1| ≤ 2 * R * (M : ℤ) := by
        have hrew : R * z' t 1 - m * z' t 0 = -((-m) * z t 0 + R * z t 1) := by
          simp only [z', Pi.neg_apply]; ring
        rw [hrew, abs_neg] at habs
        exact habs
      exact ⟨t, ht1, ht2, (0, m, (-m) * z t 0 + R * z t 1),
        ⟨hm1, hm2⟩, abs_le.mp habs', by simp [OnLine]⟩
    · have hy1 : |z ⟨j, by omega⟩ 1| ≤ z ⟨j, by omega⟩ 0 := by
        rwa [abs_of_pos hxpos] at hxy
      rcases escape_quadrant1 hM hstep hbound hnocol hj1 hjN hxpos hy1 with ⟨t, ht1, ht2, m, hm1, hm2, habs⟩
      have hrew : R * z t 1 - m * z t 0 = (-m) * z t 0 + R * z t 1 := by ring
      rw [hrew] at habs
      exact ⟨t, ht1, ht2, (0, m, (-m) * z t 0 + R * z t 1),
        ⟨hm1, hm2⟩, abs_le.mp habs, by simp [OnLine]⟩
  · have hyx : |z ⟨j, by omega⟩ 0| ≤ |z ⟨j, by omega⟩ 1| := le_of_not_ge hxy
    have hy0 : z ⟨j, by omega⟩ 1 ≠ 0 := by
      intro h1
      rw [h1, abs_zero] at hyx
      have h0 : z ⟨j, by omega⟩ 0 = 0 := abs_nonpos_iff.mp hyx
      rcases hcoord with h | h <;> exact h (by assumption)
    rcases lt_or_gt_of_ne hy0 with hyneg | hypos
    · let z' : Fin (N + 1) → Fin 2 → ℤ := fun i idx => if idx = 0 then -z i 1 else -z i 0
      have hstep' : ∀ i : Fin N, |z' i.succ 0 - z' i.castSucc 0| ≤ (M : ℤ) ∧ |z' i.succ 1 - z' i.castSucc 1| ≤ (M : ℤ) := by
        intro i
        have hs := hstep i
        refine ⟨?_, ?_⟩
        · have hr : z' i.succ 0 - z' i.castSucc 0 = -(z i.succ 1 - z i.castSucc 1) := by simp [z']; ring
          rw [hr, abs_neg]; exact hs.2
        · have hr : z' i.succ 1 - z' i.castSucc 1 = -(z i.succ 0 - z i.castSucc 0) := by simp [z']; ring
          rw [hr, abs_neg]; exact hs.1
      have hbound' : ∀ i : Fin (N + 1), |z' i 0| ≤ (M : ℤ) * (i.1 : ℤ) ∧ |z' i 1| ≤ (M : ℤ) * (i.1 : ℤ) := by
        intro i; refine ⟨?_, ?_⟩ <;> simp [z', (hbound i).1, (hbound i).2]
      have hnocol' : ∀ p q r : ℤ, (p ≠ 0 ∨ q ≠ 0) →
          (Finset.univ.filter (fun i : Fin (N + 1) => p * z' i 0 + q * z' i 1 = r)).card ≤ 2 := by
        intro p q r hpq
        have heq : Finset.univ.filter (fun i : Fin (N + 1) => p * z' i 0 + q * z' i 1 = r) =
            Finset.univ.filter (fun i : Fin (N + 1) => (-q) * z i 0 + (-p) * z i 1 = r) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, z', ↓reduceIte,
            Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]; constructor <;> intro h <;> linarith
        rw [heq]
        exact hnocol (-q) (-p) r (by rcases hpq with h | h; exact Or.inr (neg_ne_zero.mpr h); exact Or.inl (neg_ne_zero.mpr h))
      have hx' : 0 < z' ⟨j, by omega⟩ 0 := by simp [z']; omega
      have hy' : |z' ⟨j, by omega⟩ 1| ≤ z' ⟨j, by omega⟩ 0 := by
        simp only [z', ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, abs_neg]
        rw [abs_of_neg hyneg] at hyx
        exact hyx
      rcases escape_quadrant1 hM hstep' hbound' hnocol' hj1 hjN hx' hy' with ⟨t, ht1, ht2, m, hm1, hm2, habs⟩
      have hrew : R * z' t 1 - m * z' t 0 = -(R * z t 0 + (-m) * z t 1) := by
        simp only [z', ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]; ring
      rw [hrew, abs_neg] at habs
      exact ⟨t, ht1, ht2, (1, m, R * z t 0 + (-m) * z t 1),
        ⟨hm1, hm2⟩, abs_le.mp habs, by simp [OnLine]⟩
    · let z' : Fin (N + 1) → Fin 2 → ℤ := fun i idx => if idx = 0 then z i 1 else z i 0
      have hstep' : ∀ i : Fin N, |z' i.succ 0 - z' i.castSucc 0| ≤ (M : ℤ) ∧ |z' i.succ 1 - z' i.castSucc 1| ≤ (M : ℤ) := by
        intro i; have := hstep i; exact ⟨by simpa [z'] using this.2, by simpa [z'] using this.1⟩
      have hbound' : ∀ i : Fin (N + 1), |z' i 0| ≤ (M : ℤ) * (i.1 : ℤ) ∧ |z' i 1| ≤ (M : ℤ) * (i.1 : ℤ) := by
        intro i; exact ⟨by simpa [z'] using (hbound i).2, by simpa [z'] using (hbound i).1⟩
      have hnocol' : ∀ p q r : ℤ, (p ≠ 0 ∨ q ≠ 0) →
          (Finset.univ.filter (fun i : Fin (N + 1) => p * z' i 0 + q * z' i 1 = r)).card ≤ 2 := by
        intro p q r hpq
        have heq : Finset.univ.filter (fun i : Fin (N + 1) => p * z' i 0 + q * z' i 1 = r) =
            Finset.univ.filter (fun i : Fin (N + 1) => q * z i 0 + p * z i 1 = r) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, z', ↓reduceIte,
            Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]; constructor <;> intro h <;> linarith
        rw [heq]
        exact hnocol q p r hpq.symm
      have hx' : 0 < z' ⟨j, by omega⟩ 0 := by simp [z']; omega
      have hy' : |z' ⟨j, by omega⟩ 1| ≤ z' ⟨j, by omega⟩ 0 := by
        simp only [z', ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
        rwa [abs_of_pos hypos] at hyx
      rcases escape_quadrant1 hM hstep' hbound' hnocol' hj1 hjN hx' hy' with ⟨t, ht1, ht2, m, hm1, hm2, habs⟩
      have hrew : R * z' t 1 - m * z' t 0 = R * z t 0 + (-m) * z t 1 := by
        simp only [z', ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]; ring
      rw [hrew] at habs
      exact ⟨t, ht1, ht2, (1, m, R * z t 0 + (-m) * z t 1),
        ⟨hm1, hm2⟩, abs_le.mp habs, by simp [OnLine]⟩

theorem erdos_193_z2 :
    ∀ S : Set (Fin 2 → ℤ), S.Finite →
      ∀ a : ℕ → Fin 2 → ℤ, IsSWalk S a → (range a).Infinite →
      HasCollinearTriple ℚ (range (fun n ↦ (↑) ∘ a n : ℕ → Fin 2 → ℚ)) := by
  classical
  intro S hS a ha hinf
  let b : ℕ → Fin 2 → ℤ := fun n => a n - a 0
  have hb0 : b 0 = 0 := sub_self (a 0)
  have hb : IsSWalk S b := by
    intro n
    have heq : b (n + 1) - b n = a (n + 1) - a n := by
      dsimp [b]; abel
    rw [heq]
    exact ha n
  have hbinf : (range b).Infinite := by
    have hinj : Function.Injective (fun v : Fin 2 → ℤ => v - a 0) := sub_left_injective
    have hrange : range b = (fun v => v - a 0) '' range a := by
      ext v; simp [b]
    rw [hrange]
    exact hinf.image (hinj.injOn)
  by_contra hno_tri
  have hno_line : ∀ {N : ℕ} (z : Fin (N + 1) → Fin 2 → ℤ), Function.Injective z → (∀ i, z i ∈ range b) →
      ∀ p q r : ℤ, (p ≠ 0 ∨ q ≠ 0) →
      (Finset.univ.filter (fun i : Fin (N + 1) => p * z i 0 + q * z i 1 = r)).card ≤ 2 := by
    intro N z hzinj hzb p q r hpq
    by_contra hgt
    have h3 : 3 ≤ (Finset.univ.filter (fun i : Fin (N + 1) => p * z i 0 + q * z i 1 = r)).card := by omega
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq h3
    rw [Finset.card_eq_three] at hs_card
    rcases hs_card with ⟨i1, i2, i3, h12, h13, h23, rfl⟩
    have hi1 : i1 ∈ Finset.univ.filter (fun i : Fin (N + 1) => p * z i 0 + q * z i 1 = r) := hs_sub (by simp)
    have hi2 : i2 ∈ Finset.univ.filter (fun i : Fin (N + 1) => p * z i 0 + q * z i 1 = r) := hs_sub (by simp)
    have hi3 : i3 ∈ Finset.univ.filter (fun i : Fin (N + 1) => p * z i 0 + q * z i 1 = r) := hs_sub (by simp)
    have hi1' := (Finset.mem_filter.mp hi1).2
    have hi2' := (Finset.mem_filter.mp hi2).2
    have hi3' := (Finset.mem_filter.mp hi3).2
    rcases hzb i1 with ⟨n1, hn1⟩
    rcases hzb i2 with ⟨n2, hn2⟩
    rcases hzb i3 with ⟨n3, hn3⟩
    let r' : ℤ := r + p * a 0 0 + q * a 0 1
    have heq_a : ∀ (n : ℕ) (i : Fin (N + 1)), b n = z i → p * z i 0 + q * z i 1 = r →
        p * a n 0 + q * a n 1 = r' := by
      intro n i hbn hzi
      have h0 : a n 0 = z i 0 + a 0 0 := by
        have := congr_fun hbn 0; simp only [b, Pi.sub_apply] at this; linarith
      have h1 : a n 1 = z i 1 + a 0 1 := by
        have := congr_fun hbn 1; simp only [b, Pi.sub_apply] at this; linarith
      rw [h0, h1]; dsimp [r']; linarith
    have ha1 := heq_a n1 i1 hn1 hi1'
    have ha2 := heq_a n2 i2 hn2 hi2'
    have ha3 := heq_a n3 i3 hn3 hi3'
    have hne_a : ∀ {n m : ℕ} {i j : Fin (N + 1)}, b n = z i → b m = z j → i ≠ j → a n ≠ a m := by
      intro n m i j hni hmj hij hEq
      apply hij
      apply hzinj
      rw [← hni, ← hmj]
      simp [b, hEq]
    apply hno_tri
    refine ⟨((↑) ∘ a n1 : Fin 2 → ℚ), ⟨n1, rfl⟩,
            ((↑) ∘ a n2 : Fin 2 → ℚ), ⟨n2, rfl⟩,
            ((↑) ∘ a n3 : Fin 2 → ℚ), ⟨n3, rfl⟩, ?_, ?_, ?_, ?_⟩
    · exact fun h => hne_a hn1 hn2 h12 (castQ_injective h)
    · exact fun h => hne_a hn2 hn3 h23 (castQ_injective h)
    · exact fun h => hne_a hn1 hn3 h13 (castQ_injective h)
    · exact collinear_of_linear_eq hpq ha1 ha2 ha3
  rcases exists_bound_of_finite hS with ⟨M, hM, hSM⟩
  let Q : ℕ := 32 * M
  let R : ℤ := (Q : ℤ) * Q
  have hRpos : 0 < R := by positivity
  let Lines : Finset (Fin 2 × ℤ × ℤ) :=
    Finset.univ ×ˢ (Finset.Icc (-R) R ×ˢ Finset.Icc (-(2 * R * (M : ℤ))) (2 * R * (M : ℤ)))
  let L : ℕ := 2 * Lines.card + 1
  let N : ℕ := 7 ^ L
  have h1N : 1 ≤ N := Nat.one_le_pow L 7 (by omega)
  rcases exists_inj_walk hM hSM hb hbinf hb0 N with ⟨z, hz0, hzinj, hzb, hstep, hbound⟩
  have hnocol := hno_line z hzinj hzb
  have hseq : ∀ k : ℕ, k ≤ L →
      ∃ (t : Fin (k + 1) → Fin (N + 1)),
        (t 0).1 = 1 ∧
        (∀ i : Fin (k + 1), (t i).1 ≤ 7 ^ i.1) ∧
        StrictMono t ∧
        (∀ i : Fin k, ∃ l ∈ Lines, OnLine R (z (t i.succ)) l) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => ⟨1, by omega⟩, rfl, fun i => by fin_cases i; simp, ?_, fun i => Fin.elim0 i⟩
      intro i j hij; fin_cases i; fin_cases j; exact absurd hij (lt_irrefl _)
    | succ k ih =>
      intro hkL
      rcases ih (by omega) with ⟨t, ht0, htpow, htmono, htl⟩
      let j : ℕ := (t (Fin.last k)).1
      have hj1 : 1 ≤ j := by
        have h0le : (0 : Fin (k + 1)) ≤ Fin.last k := Fin.zero_le _
        have hle := htmono.monotone h0le
        have : (t 0).1 ≤ (t (Fin.last k)).1 := hle
        omega
      have hjpow : j ≤ 7 ^ k := htpow (Fin.last k)
      have hj7 : 5 * j + 2 ≤ 7 ^ (k + 1) := by
        have : 5 * j + 2 ≤ 7 * j := by omega
        calc 5 * j + 2 ≤ 7 * j := this
          _ ≤ 7 * 7 ^ k := Nat.mul_le_mul_left 7 hjpow
          _ = 7 ^ (k + 1) := by ring
      have hjN : 5 * j + 2 ≤ N := le_trans hj7 (Nat.pow_le_pow_right (by omega) hkL)
      rcases escape_any hM hz0 hzinj hstep hbound hnocol hj1 hjN with ⟨t_next, htn1, htn2, l, hm_bnd, hc_bnd, hon⟩
      let t' : Fin (k + 2) → Fin (N + 1) := Fin.snoc t t_next
      have hl_mem : l ∈ Lines := by
        simp only [Lines, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
        exact ⟨hm_bnd, hc_bnd⟩
      refine ⟨t', ?_, ?_, ?_, ?_⟩
      · simp only [t']; exact ht0
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp only [t', Fin.snoc_last, Fin.val_last]
          exact le_trans htn2 hj7
        · intro i'
          simp only [t', Fin.snoc_castSucc, Fin.val_castSucc]
          exact htpow i'
      · intro a b hab
        revert a hab
        refine Fin.lastCases ?_ ?_ b
        · intro a
          refine Fin.lastCases ?_ ?_ a
          · intro hab; exact absurd hab (lt_irrefl _)
          · intro a' _
            simp only [t', Fin.snoc_last, Fin.snoc_castSucc]
            have hle : t a' ≤ t (Fin.last k) := htmono.monotone (Fin.le_last a')
            exact lt_of_le_of_lt hle (show t (Fin.last k) < t_next from htn1)
        · intro b' a
          refine Fin.lastCases ?_ ?_ a
          · intro hab; exact absurd hab (not_lt.mpr (Fin.le_last b'.castSucc))
          · intro a' hab
            simp only [t', Fin.snoc_castSucc]
            exact htmono (Fin.castSucc_lt_castSucc_iff.mp hab)
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · refine ⟨l, hl_mem, ?_⟩
          have hlast : (Fin.last k).succ = Fin.last (k + 1) := Fin.succ_last k
          rw [hlast]
          simp only [t', Fin.snoc_last]
          exact hon
        · intro i'
          have hcs : i'.castSucc.succ = i'.succ.castSucc := Fin.succ_castSucc i'
          rw [hcs]
          simp only [t', Fin.snoc_castSucc]
          exact htl i'
  rcases hseq L (le_refl L) with ⟨t, _, _, htmono, htl⟩
  let lineOf : Fin L → Fin 2 × ℤ × ℤ := fun i => Classical.choose (htl i)
  have hline_mem : ∀ i : Fin L, lineOf i ∈ Lines := fun i => (Classical.choose_spec (htl i)).1
  have hline_on : ∀ i : Fin L, OnLine R (z (t i.succ)) (lineOf i) := fun i => (Classical.choose_spec (htl i)).2
  have hcard_le : (Finset.univ : Finset (Fin L)).card ≤ Lines.card * 2 := by
    have h1 := Finset.card_le_mul_card_image (s := (Finset.univ : Finset (Fin L))) (f := lineOf) (n := 2)
      (fun l _ => by
        have hinj : Function.Injective (fun i : Fin L => t i.succ) := fun a b h =>
          Fin.succ_injective _ (htmono.injective h)
        have hfib_le : ((Finset.univ : Finset (Fin L)).filter (fun i => lineOf i = l)).card ≤
            (Finset.univ.filter (fun idx : Fin (N + 1) => OnLine R (z idx) l)).card := by
          rw [← Finset.card_image_of_injective _ hinj]
          apply Finset.card_le_card
          intro idx hidx
          rcases Finset.mem_image.mp hidx with ⟨i, hi, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          rw [← hi]
          exact hline_on i
        have hline_le : (Finset.univ.filter (fun idx : Fin (N + 1) => OnLine R (z idx) l)).card ≤ 2 := by
          by_cases htag : l.1 = 0
          · simpa [OnLine, htag] using hnocol (-l.2.1) R l.2.2 (Or.inr (ne_of_gt hRpos))
          · simpa [OnLine, htag] using hnocol R (-l.2.1) l.2.2 (Or.inl (ne_of_gt hRpos))
        exact hfib_le.trans hline_le)
    have himg : ((Finset.univ : Finset (Fin L)).image lineOf) ⊆ Lines := by
      intro l hl
      rcases Finset.mem_image.mp hl with ⟨i, _, rfl⟩
      exact hline_mem i
    have h2 := Finset.card_le_card himg
    omega
  simp only [Finset.card_univ, Fintype.card_fin] at hcard_le
  omega

end Erdos193
