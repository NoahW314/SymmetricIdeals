/-
Copyright (c) 2026 Noah Walker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noah Walker
-/
module

public import Mathlib

import SymmetricIdeals.Homogeneous.Basic

/-!
Mathlib defines the maximum degree of a monomial that appears in a polynomial as the `totalDegree`,
but we often have occasion to use the minimum degree appearing in a polynomial.  We develop that
theory here, calling them `lowestDegree` and `highestDegree`.
-/

public section

open MvPolynomial

variable {α R : Type*} [CommSemiring R]

noncomputable def highestDegree (p : MvPolynomial α R) := sSup {i | homogeneousComponent i p ≠ 0}
noncomputable def lowestDegree (p : MvPolynomial α R) := sInf {i | homogeneousComponent i p ≠ 0}

@[simp]
lemma highestDegree_zero : highestDegree (0 : MvPolynomial α R) = 0 := by
  simp [highestDegree]

@[simp]
lemma lowestDegree_zero : lowestDegree (0 : MvPolynomial α R) = 0 := by
  simp [lowestDegree]

private lemma bddAbove_setOf_homogeneousComponent {p : MvPolynomial α R} :
    BddAbove {i | homogeneousComponent i p ≠ 0} := by
  rw [bddAbove_def]
  use p.totalDegree
  intro i hi
  rw [Set.mem_ofPred] at hi
  contrapose! hi
  exact homogeneousComponent_eq_zero i p hi

private lemma nonempty_setOf_homogeneousComponent {p : MvPolynomial α R} (hp : p ≠ 0) :
    {i | homogeneousComponent i p ≠ 0}.Nonempty := by
  rw [← sum_homogeneousComponent p] at hp
  apply Finset.exists_ne_zero_of_sum_ne_zero at hp
  obtain ⟨i, hi, hp⟩ := hp
  use i
  rwa [Set.mem_ofPred]

lemma lowestDegree_eq_iff {n : ℕ} {p : MvPolynomial α R} (hp : p ≠ 0) : lowestDegree p = n ↔
    homogeneousComponent n p ≠ 0 ∧ ∀ k < n, homogeneousComponent k p = 0 := by
  constructor
  · intro h
    constructor
    · exact h ▸ Nat.sInf_mem (nonempty_setOf_homogeneousComponent hp)
    · subst h
      intro k hk
      have := notMem_of_lt_csInf hk (by simp)
      simpa using this
  · intro ⟨hn, h⟩
    refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ?_ ?_ ?_
    · exact nonempty_setOf_homogeneousComponent hp
    · grind
    · simp only [ne_eq, Set.mem_ofPred_eq]
      intro i hi
      use n

lemma lowestDegree_le_highestDegree (p : MvPolynomial α R) : lowestDegree p ≤ highestDegree p := by
  by_cases hp : p = 0
  · simp [hp]
  refine csInf_le_csSup (nonempty_setOf_homogeneousComponent hp) ?_
    bddAbove_setOf_homogeneousComponent
  rw [bddBelow_def]
  use 0
  simp

lemma homogeneousComponent_eq_zero_of_lt_lowestDegree {p : MvPolynomial α R} {i : ℕ}
    (h : i < lowestDegree p) : homogeneousComponent i p = 0 := by
  contrapose! h
  refine Nat.sInf_le ?_
  rwa [Set.mem_ofPred]

lemma lowestDegree_le_of_homogeneousComponent_ne_zero {f : MvPolynomial α R} {n : ℕ}
    (h : homogeneousComponent n f ≠ 0) : lowestDegree f ≤ n := by
  contrapose! h
  exact homogeneousComponent_eq_zero_of_lt_lowestDegree h

lemma highestDegree_of_isHomogeneous {n : ℕ} {f : MvPolynomial α R} (h : f.IsHomogeneous n)
    (h0 : f ≠ 0) : highestDegree f = n := by
  simp [highestDegree, homogeneousComponent_of_mem h, h0]

lemma lowestDegree_of_isHomogeneous {n : ℕ} {f : MvPolynomial α R} (h : f.IsHomogeneous n)
    (h0 : f ≠ 0) : lowestDegree f = n := by
  simp [lowestDegree, homogeneousComponent_of_mem h, h0]

@[simp]
lemma highestDegree_eq_zero_of_isEmpty [IsEmpty α] (f : MvPolynomial α R) :
    highestDegree f = 0 := by
  by_cases! h0 : f = 0
  · simp [h0]
  exact highestDegree_of_isHomogeneous (isHomogeneous_of_isEmpty _ _ f) h0

@[simp]
lemma lowestDegree_eq_zero_of_isEmpty [IsEmpty α] (f : MvPolynomial α R) :
    lowestDegree f = 0 := by
  by_cases! h0 : f = 0
  · simp [h0]
  exact lowestDegree_of_isHomogeneous (isHomogeneous_of_isEmpty _ _ f) h0

lemma homogeneousComponent_highestDegree_ne_zero {p : MvPolynomial α R} (hp : p ≠ 0) :
    homogeneousComponent (highestDegree p) p ≠ 0 := by
  suffices highestDegree p ∈ {i | homogeneousComponent i p ≠ 0} by rwa [Set.mem_ofPred] at this
  exact Nat.sSup_mem (nonempty_setOf_homogeneousComponent hp)
    bddAbove_setOf_homogeneousComponent

lemma homogeneousComponent_lowestDegree_ne_zero {p : MvPolynomial α R} (hp : p ≠ 0) :
    homogeneousComponent (lowestDegree p) p ≠ 0 := by
  suffices lowestDegree p ∈ {i | homogeneousComponent i p ≠ 0} by rwa [Set.mem_ofPred] at this
  exact Nat.sInf_mem (nonempty_setOf_homogeneousComponent hp)

lemma highestDegree_eq_totalDegree {p : MvPolynomial α R} : highestDegree p = p.totalDegree := by
  by_cases hp0 : p = 0
  · simp [hp0]
  refine le_antisymm ?_ ?_
  · by_contra! h
    exact homogeneousComponent_highestDegree_ne_zero hp0 (homogeneousComponent_eq_zero _ _ h)
  · simp only [totalDegree, highestDegree, ne_eq, Finset.sup_le_iff, mem_support_iff]
    intro d hd
    refine le_csSup bddAbove_setOf_homogeneousComponent ?_
    rw [Finsupp.sum, Set.mem_ofPred_eq]
    contrapose hd
    apply_fun AddMonoidAlgebra.coeff at hd
    rw [Finsupp.ext_iff] at hd
    specialize hd d
    simpa [coeff_homogeneousComponent, Finsupp.degree_apply] using hd

theorem highestDegree_mul [NoZeroDivisors R] {p q : MvPolynomial α R} (hp : p ≠ 0) (hq : q ≠ 0) :
    highestDegree (p * q) = highestDegree p + highestDegree q := by
  simp only [highestDegree_eq_totalDegree]
  exact totalDegree_mul_of_isDomain hp hq

lemma homogeneousComponent_lowestDegree_add_mul {p q : MvPolynomial α R} :
    homogeneousComponent (lowestDegree p + lowestDegree q) (p * q) =
    (homogeneousComponent (lowestDegree p) p) * (homogeneousComponent (lowestDegree q) q) := by
  rw [homogeneousComponent_mul, Finset.sum_eq_single_of_mem (lowestDegree p, lowestDegree q)]
  · rw [Finset.HasAntidiagonal.mem_antidiagonal]
  intro x hx hxl
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  wlog! hxp : x.1 > lowestDegree p
  · rw [add_comm x.1, add_comm (lowestDegree p)] at hx
    specialize this (x.2, x.1) hx ?_ ?_
    · grind
    · grind
    · rwa [mul_comm]
  have hxq : x.2 < lowestDegree q := by grind
  rw [homogeneousComponent_eq_zero_of_lt_lowestDegree hxq, mul_zero]

theorem lowestDegree_mul [NoZeroDivisors R] {p q : MvPolynomial α R} (hp : p ≠ 0) (hq : q ≠ 0) :
    lowestDegree (p * q) = lowestDegree p + lowestDegree q := by
  refine le_antisymm ?_ ?_
  · refine Nat.sInf_le ?_
    rw [Set.mem_ofPred, homogeneousComponent_lowestDegree_add_mul]
    exact mul_ne_zero (homogeneousComponent_lowestDegree_ne_zero hp)
      (homogeneousComponent_lowestDegree_ne_zero hq)
  · refine le_csInf (nonempty_setOf_homogeneousComponent (mul_ne_zero hp hq)) ?_
    intro i hi
    rw [Set.mem_ofPred] at hi
    suffices ∃ j k, j + k = i ∧ lowestDegree p ≤ j ∧ lowestDegree q ≤ k by grind
    rw [homogeneousComponent_mul] at hi
    apply Finset.exists_ne_zero_of_sum_ne_zero at hi
    obtain ⟨x, hi, hx⟩ := hi
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hi
    rw [mul_ne_zero_iff] at hx
    use x.1, x.2
    constructor
    · exact hi
    constructor
    · exact Nat.sInf_le hx.1
    · exact Nat.sInf_le hx.2

theorem isHomogeneous_iff_lowestDegree_eq_highestDegree {p : MvPolynomial α R} :
    p.IsHomogeneous p.totalDegree ↔ highestDegree p = lowestDegree p := by
  by_cases! hp0 : p = 0
  · simp [hp0, isHomogeneous_zero]
  constructor
  · intro h
    unfold highestDegree lowestDegree
    suffices {i | homogeneousComponent i p ≠ 0} = {p.totalDegree} by simp [this]
    ext i
    simp [homogeneousComponent_of_mem h, hp0]
  · intro h
    suffices {i | homogeneousComponent i p ≠ 0} = {p.totalDegree} by
      suffices p = homogeneousComponent p.totalDegree p by
        nth_rw 1 [this]
        exact homogeneousComponent_isHomogeneous p.totalDegree p
      suffices ∀ i < p.totalDegree, homogeneousComponent i p = 0 by
        nth_rw 1 [← sum_homogeneousComponent p]
        rw [Finset.sum_eq_single_of_mem]
        · exact Finset.self_mem_range_succ p.totalDegree
        · grind
      intro i hi
      contrapose! hi
      refine le_of_eq ?_
      suffices i ∈ {p.totalDegree} by
        rw [Set.mem_singleton_iff] at this
        exact this.symm
      rwa [← this, Set.mem_ofPred]
    ext i
    simp only [ne_eq, Set.mem_ofPred_eq, ← highestDegree_eq_totalDegree, Set.mem_singleton_iff]
    constructor
    · intro hi
      refine le_antisymm (le_csSup bddAbove_setOf_homogeneousComponent hi) ?_
      rw [h, lowestDegree]
      exact Nat.sInf_le hi
    · intro hi
      rw [hi]
      exact homogeneousComponent_highestDegree_ne_zero hp0

lemma isHomogeneous_of_dvd_isHomogeneous [NoZeroDivisors R] {p q : MvPolynomial α R} {n : ℕ}
    (hp : p.IsHomogeneous n) (hp0 : p ≠ 0) (h : q ∣ p) : q.IsHomogeneous q.totalDegree := by
  obtain ⟨r, hr⟩ := h
  have hq0 : q ≠ 0 := by lia
  have hr0 : r ≠ 0 := by lia
  rw [isHomogeneous_iff_lowestDegree_eq_highestDegree]
  rw [← IsHomogeneous.totalDegree hp hp0, isHomogeneous_iff_lowestDegree_eq_highestDegree, hr,
    highestDegree_mul hq0 hr0, lowestDegree_mul hq0 hr0] at hp
  have hq := lowestDegree_le_highestDegree q
  have hr := lowestDegree_le_highestDegree r
  lia
