/-
Copyright (c) 2026 Noah Walker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noah Walker
-/
module

public import SymmetricIdeals.Homogeneous.SingleDegGen
public import SymmetricIdeals.Symmetry.Basic

/-!
This file contains some helpful lemmas about how various homogeneous constructions like minDeg and
isSingleDegGen interact with symmetric constructions like symmSpan.
-/

public section

open MvPolynomial Rename Equiv

attribute [local instance] MvPolynomial.gradedAlgebra

variable {α R : Type*} [CommSemiring R] {I : Ideal (MvPolynomial α R)}

theorem isSingleDegGen_symmSpan {p : MvPolynomial α R} {n : ℕ} (h : p.IsHomogeneous n) :
    IsSingleDegGen (symmSpan {p}) := by
  rw [isSingleDegGen_iff]
  use n, symmSet {p}
  simp [symmSet_subset_homogSub_of_isHomogeneous h]

lemma minDeg_symmSpan {f : MvPolynomial α R} {n : ℕ} (h : f.IsHomogeneous n) (h0 : f ≠ 0) :
    minDeg (symmSpan {f}) = n := by
  refine minDeg_homog ?_ ?_
  · use f
    simp only [mem_symmSet_singleton_self, ne_eq, h0, not_false_eq_true, and_self]
  · rw [symmSet_le_iff isSymmetric_homogeneousSubmodule]
    simp [h]

lemma lowestDegree_perm {f : MvPolynomial α R} {σ : Perm α} :
    lowestDegree (σ • f) = lowestDegree f := by
  by_cases! hf : f = 0
  · simp [hf]
  have hf' : σ • f ≠ 0 := (smul_ne_zero_iff_ne σ).mpr hf
  simp [lowestDegree_eq_iff hf', ← symmAct_homogeneousComponent, ne_eq, smul_eq_zero_iff_eq,
    ← lowestDegree_eq_iff hf]

-- lemma minDeg_gen_eq {f : MvPolynomial α R} (h : I = symmSpan {f})
--     (hI : I.IsHomogeneous (homogeneousSubmodule α R)) : minDeg I = lowestDegree f := by

lemma exists_homog_gen_of_isPSI_isSingleDegGen (hI : IsSingleDegGen I)
    (h : IsPrincipalSymmetric I) :
    ∃ f, f.IsHomogeneous (minDeg I) ∧ I = symmSpan {f} := by
  obtain ⟨f, h'⟩ := isPSI_iff.mp h
  by_cases hb : I = ⊥
  · use 0
    simp [isHomogeneous_zero, hb]
  · apply minDeg_mem at hb
    specialize hb (isHomogeneous_of_isSingleDegGen hI)
    rw [Set.mem_ofPred] at hb
    use (homogeneousComponent (minDeg I) f)
    constructor
    · exact homogeneousComponent_isHomogeneous (minDeg I) f
    have hssI : symmSpan {homogeneousComponent (minDeg I) f} ≤ I := by
      rw [symmSpan_singleton_le_iff_mem (isSymmetric_of_isPSI h)]
      refine homogeneousComponent_mem_of_mem (isHomogeneous_of_isSingleDegGen hI) ?_ _
      simp [h']
    suffices homogeneousSubmoduleI (minDeg I) I =
        homogeneousSubmoduleI (minDeg I) (symmSpan {(homogeneousComponent (minDeg I)) f}) by
      apply eq_of_homogSubI_eq hI
        <| isSingleDegGen_symmSpan (homogeneousComponent_isHomogeneous (minDeg I) f)
      rw [this]
      congr 1
      have hfz : homogeneousComponent (minDeg I) f ≠ 0 := by
        contrapose hb
        rw [this, hb, symmSpan_zero, ← Submodule.zero_eq_bot]
        simp [Submodule.zero_eq_bot]
      rw [symmSpan, minDeg_homog]
      · use homogeneousComponent (minDeg I) f
        simp only [mem_symmSet_singleton_self, ne_eq, hfz, not_false_eq_true, and_true]
      · exact symmSet_subset_homogSub_of_isHomogeneous
          (homogeneousComponent_isHomogeneous (minDeg I) f)
    suffices homogeneousSubmoduleI (minDeg I) I ≥ homogeneousSubmoduleI (minDeg I)
        (symmSpan {(homogeneousComponent (minDeg I)) f}) by
      apply antisymm this
      suffices ⇑(homogeneousComponent (minDeg I)) '' symmSet {f} =
          symmSet {(homogeneousComponent (minDeg I)) f} by
        rw [symmSpan, ← this]
        exact homogComps_gen_singleDegGen_ideal hI h'
      ext p
      simp only [Set.mem_image, mem_symmSet_singleton, exists_exists_eq_and,
        symmAct_homogeneousComponent]
    apply homogSubI_monotone (minDeg I) hssI
