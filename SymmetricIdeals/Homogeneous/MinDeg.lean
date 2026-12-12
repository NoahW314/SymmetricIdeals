/-
Copyright (c) 2026 Noah Walker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noah Walker
-/
module

public import SymmetricIdeals.Homogeneous.Basic

/-!
Define the `minDeg` of an ideal as the minimum degree in which I contains a nonzero element.  This
notion is defined for all ideals, but it is only well-behaved for homogeneous ideals.
-/

public section

open MvPolynomial

variable {α R : Type*} [CommSemiring R] {I : Ideal (MvPolynomial α R)}

attribute [local instance] MvPolynomial.gradedAlgebra

-- Unfolding this definition is often helpful, but typically not the right move, so we make this an
--  exposed definition.  It is a definition and not an abbrev so that automation like simp doesn't
--  normally try to unfold it.  It is exposed so that we can choose to unfold it when necessary.
noncomputable
def minDeg (I : Ideal (MvPolynomial α R)) := sInf {n : ℕ | (homogeneousSubmoduleI n I) ≠ ⊥}

@[simp]
lemma minDeg_bot : minDeg (⊥ : Ideal (MvPolynomial α R)) = 0 := by
  simp [minDeg, homogeneousSubmoduleI]

@[simp]
lemma minDeg_top : minDeg (⊤ : Ideal (MvPolynomial α R)) = 0 := by
  rcases subsingleton_or_nontrivial R with h | h
  · simp [Submodule.eq_bot_of_subsingleton]
  · simp [minDeg, ← Submodule.zero_eq_bot, homogeneousSubmoduleI]

@[simp]
lemma minDeg_of_isEmpty [IsEmpty α] : minDeg I = 0 := by
  simp [minDeg]
  grind

lemma eq_bot_of_empty_minDeg (h : I.IsHomogeneous (homogeneousSubmodule α R))
    (hIB : {n | homogeneousSubmoduleI n I ≠ ⊥} = ∅) : I = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro p hp
  rw [← sum_homogeneousComponent p]
  refine Finset.sum_eq_zero ?_
  intro i _
  contrapose! hIB
  use i
  simp only [ne_eq, Submodule.eq_bot_iff, Submodule.mem_inf, mem_homogeneousSubmodule,
    Submodule.restrictScalars_mem, and_imp, not_forall, Set.mem_ofPred_eq]
  use homogeneousComponent i p
  simp [hIB, homogeneousComponent_isHomogeneous, homogeneousComponent_mem_of_mem h hp]

lemma minDeg_mem (h : I ≠ ⊥) (hI : I.IsHomogeneous (homogeneousSubmodule α R)) :
    minDeg I ∈ {n : ℕ | (homogeneousSubmoduleI n I) ≠ ⊥} := by
  refine Nat.sInf_mem ?_
  contrapose! h
  exact eq_bot_of_empty_minDeg hI h

lemma minDeg_le {n : ℕ} (hn : homogeneousSubmoduleI n I ≠ ⊥) : minDeg I ≤ n := Nat.sInf_le hn

lemma lt_minDeg [Nonempty α] {n : ℕ} (h : I ≠ ⊥) (hI : I.IsHomogeneous (homogeneousSubmodule α R))
    (hn : homogeneousSubmoduleI n I = ⊥) :
    n < minDeg I := by
  rw [Nat.lt_iff_add_one_le]
  refine le_csInf ?_ ?_
  · contrapose! h
    exact eq_bot_of_empty_minDeg hI h
  · simp only [ne_eq, Set.mem_ofPred_eq]
    intro k hk
    contrapose! hn
    exact homogSubI_ne_bot_of_ne_bot _ (Nat.lt_add_one_iff.mp hn) hk

lemma le_minDeg [Nonempty α] {n : ℕ} (h : I ≠ ⊥) (hI : I.IsHomogeneous (homogeneousSubmodule α R))
    (hn : homogeneousSubmoduleI (n - 1) I = ⊥) :
    n ≤ minDeg I := by
  have hn := lt_minDeg h hI hn
  lia

lemma minDeg_mem' (h : minDeg I ≠ 0) : minDeg I ∈ {n : ℕ | (homogeneousSubmoduleI n I) ≠ ⊥} := by
  refine Nat.sInf_mem ?_
  contrapose! h
  simp [minDeg, h]

lemma nonzero_homog_of_ne_bot (h : I ≠ ⊥) (hI : I.IsHomogeneous (homogeneousSubmodule α R)) :
    ∃ p ∈ I, p ≠ 0 ∧ p.IsHomogeneous (minDeg I) := by
  obtain ⟨p, h⟩ := Submodule.exists_mem_ne_zero_of_ne_bot <| minDeg_mem h hI
  simp at h
  use p
  tauto

lemma nonzero_homog_of_minDeg_nonzero (h : minDeg I ≠ 0) :
    ∃ p ∈ I, p ≠ 0 ∧ p.IsHomogeneous (minDeg I) := by
  obtain ⟨p, h⟩ := Submodule.exists_mem_ne_zero_of_ne_bot <| minDeg_mem' h
  simp at h
  use p
  tauto

theorem minDeg_antitone {J : Ideal (MvPolynomial α R)}
    (hI : I.IsHomogeneous (homogeneousSubmodule α R)) (hb : I ≠ ⊥) (hIJ : I ≤ J) :
    minDeg I ≥ minDeg J := by
  refine Nat.sInf_le ?_
  simp only [ne_eq, ← bot_lt_iff_ne_bot, Set.mem_ofPred_eq]
  refine lt_of_lt_of_le ?_ (homogSubI_monotone _ hIJ)
  rw [bot_lt_iff_ne_bot]
  exact minDeg_mem hb hI


-- TODO: upstream of remove?
@[simp]
lemma SetLike.mem_homogeneousSubmonoid {ι R S : Type*} [SetLike S R] [AddMonoid ι] [Monoid R]
    (A : ι → S) [SetLike.GradedMonoid A] {x : R} :
    x ∈ SetLike.homogeneousSubmonoid A ↔ SetLike.IsHomogeneousElem A x := by rfl

-- TODO: upstream or remove?
@[simp]
lemma isHomogeneousElem_homogeneousSubmodule {α R : Type*} [CommSemiring R] {x : MvPolynomial α R} :
    SetLike.IsHomogeneousElem (homogeneousSubmodule α R) x ↔ ∃ n, x.IsHomogeneous n := by rfl

-- TODO: upstream
lemma X_pow_ne_zero {σ R : Type*} [Nontrivial R] [CommSemiring R] (s : σ) (n : ℕ) :
    (X (R := R) s ^ n) ≠ 0 := (isRegular_X_pow _).ne_zero

-- TODO: upstream
lemma Ideal.IsHomogeneous.pow {ι σ A : Type*} [CommSemiring A] [DecidableEq ι] [AddMonoid ι]
    [SetLike σ A] [AddSubmonoidClass σ A] {𝒜 : ι → σ} [GradedRing 𝒜] {I : Ideal A}
    (HI : Ideal.IsHomogeneous 𝒜 I) (n : ℕ) : Ideal.IsHomogeneous 𝒜 (I ^ n) := by
  induction n with
  | zero => simp [top]
  | succ n ih => simp [pow_succ, mul ih HI]

-- TODO: upstream
lemma idealOfVars_isHomogeneous {σ R : Type*} [CommSemiring R] :
    (idealOfVars σ R).IsHomogeneous (homogeneousSubmodule σ R) :=
  Ideal.homogeneous_span _ _ (by grind [isHomogeneousElem_homogeneousSubmodule, isHomogeneous_X])


lemma minDeg_idealOfVars [Nonempty α] [Nontrivial R] (n : ℕ) :
    minDeg (idealOfVars α R ^ n) = n := by
  by_cases! hn : n = 0
  · simp [hn]
  have h : ∃ x : MvPolynomial α R, x.IsHomogeneous n ∧
      (∀ d : α →₀ ℕ, x.coeff d ≠ 0 → n ≤ Finsupp.degree d) ∧ x ≠ 0 := by
    inhabit α
    use (X default) ^ n
    constructor
    · exact isHomogeneous_X_pow default n
    · classical simp [coeff_X_pow, (isRegular_X_pow _).ne_zero]
  refine le_antisymm ?_ ?_
  · refine minDeg_le ?_
    simpa [Submodule.eq_bot_iff, mem_pow_idealOfVars_iff]
  · refine le_minDeg ?_ ?_ ?_
    · simp only [ne_eq, Submodule.eq_bot_iff, mem_pow_idealOfVars_iff, mem_support_iff, not_forall]
      obtain ⟨x, hx⟩ := h
      use x, hx.2.1, hx.2.2
    · exact Ideal.IsHomogeneous.pow idealOfVars_isHomogeneous _
    · simp only [Submodule.eq_bot_iff, Submodule.mem_inf, mem_homogeneousSubmodule,
        Submodule.restrictScalars_mem, mem_pow_idealOfVars_iff, mem_support_iff, ne_eq, and_imp]
      intro f hf h
      contrapose! h
      obtain ⟨d, hd⟩ := exists_coeff_ne_zero h
      use d
      simp only [ne_eq, hd, not_false_eq_true, true_and]
      contrapose! hd
      exact hf.coeff_eq_zero (by lia)

@[simp]
theorem minDeg_homog {n : ℕ} {S : Set (MvPolynomial α R)} (hS : ∃ p ∈ S, p ≠ 0)
    (h : S ⊆ homogeneousSubmodule α R n) : minDeg (Ideal.span S) = n := by
  have hn : n ∈ {n | homogeneousSubmoduleI n (Ideal.span S) ≠ ⊥} := by
    simp [homogSubI_span n S h, Submodule.span_eq_bot, hS]
  refine le_antisymm (Nat.sInf_le hn) ?_
  refine le_csInf (by use n) ?_
  simp only [ne_eq, Submodule.eq_bot_iff, Submodule.mem_inf, mem_homogeneousSubmodule,
    Submodule.restrictScalars_mem, and_imp, not_forall, Set.mem_ofPred_eq, forall_exists_index]
  intro m p hp hpS hp0
  by_contra! hnm
  rw [Submodule.mem_span_iff_exists_finset_subset] at hpS
  obtain ⟨f, T, hTS, hfT, hps⟩ := hpS
  suffices ∀ i ∈ Finset.range (p.totalDegree + 1), (homogeneousComponent i p) = 0 by
    rw [← sum_homogeneousComponent p] at hp0
    apply Finset.sum_eq_zero at this
    contradiction
  intro i hi
  rw [IsHomogeneous.totalDegree hp hp0, Finset.mem_range] at hi
  apply Nat.lt_of_lt_of_le hi at hnm
  simp only [← hps, smul_eq_mul, map_sum]
  refine Finset.sum_eq_zero ?_
  intro x hxT
  rw [homogeneousComponent_mul]
  refine Finset.sum_eq_zero ?_
  intro a ha
  refine mul_eq_zero_of_right _ ?_
  apply hTS at hxT
  apply h at hxT
  simp [homogeneousComponent_of_mem hxT]
  grind [Finset.HasAntidiagonal.mem_antidiagonal]

lemma minDeg_iSup {ι : Type*} {I : ι → Ideal (MvPolynomial α R)}
    (h : ∀ i, (I i).IsHomogeneous (homogeneousSubmodule α R)) (hI : ∀ i, I i ≠ 0) :
    minDeg (⨆ i, I i) = ⨅ i, minDeg (I i) := by
  cases isEmpty_or_nonempty ι
  · simp
  cases isEmpty_or_nonempty α
  · simp
  by_cases! hIT : ∃ i, minDeg (I i) = 0
  · obtain ⟨i, hi⟩ := hIT
    have hd : ⨅ i, minDeg (I i) = 0 := by
      rw [← bot_eq_zero] at hi
      rw [← bot_eq_zero, eq_bot_iff, ← hi]
      exact ciInf_le (by simp) i
    rw [hd, ← Nat.le_zero, ← hi]
    exact minDeg_antitone (h i) (hI i) <| le_iSup _ _
  refine le_antisymm ?_ ?_
  · refine le_csInf (Set.range_nonempty _) ?_
    simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
    exact fun i ↦ minDeg_antitone (h i) (hI i) (le_iSup _ i)
  · refine le_minDeg ?_ (Ideal.IsHomogeneous.iSup h) ?_
    · simp only [ne_eq, iSup_eq_bot, not_forall]
      inhabit ι
      use default
      exact hI default
    · simp only [homogSubI_iSup h, iSup_eq_bot]
      intro i
      suffices (⨅ i, minDeg (I i)) - 1 < minDeg (I i) by
        contrapose! this
        exact minDeg_le this
      suffices ⨅ i, minDeg (I i) ≠ 0 by
        rw [Nat.lt_iff_add_one_le, show (⨅ i, minDeg (I i)) - 1 + 1 = ⨅ i, minDeg (I i) by lia]
        exact ciInf_le (by simp) i
      simpa [ne_eq, iInf, Nat.sInf_eq_zero]

lemma minDeg_homogeneousSubmodule [Nonempty α] [Nontrivial R] {n : ℕ} :
    minDeg (Ideal.span (SetLike.coe (homogeneousSubmodule α R n))) = n := by
  refine minDeg_homog ?_ (by rfl)
  inhabit α
  use (X default) ^ n
  simp [isHomogeneous_X_pow default n, (isRegular_X_pow _).ne_zero]

section Field

variable {R : Type*} [Field R] {I : Ideal (MvPolynomial α R)}

lemma top_of_zero_mem_minDeg (h : 0 ∈ {n | homogeneousSubmoduleI n I ≠ ⊥}) : I = ⊤ := by
  simp only [ne_eq, Submodule.eq_bot_iff, Submodule.mem_inf, mem_homogeneousSubmodule,
    Submodule.restrictScalars_mem, and_imp, not_forall, Set.mem_ofPred_eq] at h
  obtain ⟨p, hph, hp, hp0⟩ := h
  refine Ideal.eq_top_of_isUnit_mem _ hp ?_
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hph
  rw [hph, C_eq_zero] at hp0
  rw [hph]
  exact IsUnit.map C <| Ne.isUnit hp0

lemma minDeg_eq_zero_iff (h : I.IsHomogeneous (homogeneousSubmodule α R)) :
    minDeg I = 0 ↔ I = ⊤ ∨ I = ⊥ := by
  constructor
  · rw [minDeg, Nat.sInf_eq_zero]
    intro hI
    rcases hI with hIT | hIB
    · left; exact top_of_zero_mem_minDeg hIT
    · right; exact eq_bot_of_empty_minDeg h hIB
  · grind [minDeg_top, minDeg_bot]

lemma zero_of_minDeg_zero (hh : I.IsHomogeneous (homogeneousSubmodule α R)) (hIT : I ≠ ⊤)
    (h : minDeg I = 0) : I = 0 := by
  rw [Submodule.zero_eq_bot]
  rw [minDeg_eq_zero_iff hh] at h
  tauto

end Field
