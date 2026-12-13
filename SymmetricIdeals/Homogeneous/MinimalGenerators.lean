/-
Copyright (c) 2026 Noah Walker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noah Walker
-/
module

public import Mathlib
public import SymmetricIdeals.Homogeneous.SingleDegGen

/-!
Define the minimum size of a generating set of an ideal.  The main result is `mgs_eq_finrank`, which
shows that this number is the rank of the minimal degree component when an ideal is generated in a
single degree.
-/

public section

variable {R : Type*} [Semiring R]

noncomputable
def minGenSize (I : Ideal R) : ℕ :=
  sInf (Finset.card '' {S : Finset R | 0 ∉ S ∧ I = Ideal.span ↑S})

variable {I : Ideal R}

lemma mgs_def : minGenSize I = sInf (Finset.card '' {S : Finset R | 0 ∉ S ∧ I = Ideal.span ↑S}) :=
  by rfl

@[simp]
lemma mgs_bot : minGenSize (⊥ : Ideal R) = 0 := by
  simp [minGenSize, Nat.sInf_eq_zero]

lemma mgs_pos [hnr : IsNoetherianRing R] (h : I ≠ ⊥) : minGenSize I > 0 := by
  simp only [minGenSize, gt_iff_lt, Nat.pos_iff_ne_zero, ne_eq, Nat.sInf_eq_zero, Set.mem_image,
    Set.mem_ofPred_eq, Finset.card_eq_zero, exists_eq_right, Finset.notMem_empty, not_false_eq_true,
    Finset.coe_empty, Submodule.span_empty, h, and_false, ← Set.not_nonempty_iff_eq_empty,
    Set.image_nonempty, false_or, not_not]
  obtain ⟨S, hspan⟩ := ((isNoetherianRing_iff_ideal_fg R).mp hnr) I
  classical use S \ {0}
  simp [hspan]

@[simp]
lemma mgs_top [Nontrivial R] : minGenSize (⊤ : Ideal R) = 1 := by
  unfold minGenSize
  refine antisymm (Nat.sInf_le ?_) ?_
  · simp only [Set.mem_image, Set.mem_ofPred_eq]
    use {1}
    simp
  · simp only [Nat.one_le_iff_ne_zero, ne_eq, Nat.sInf_eq_zero, Set.mem_image, Set.mem_ofPred_eq,
      Finset.card_eq_zero, exists_eq_right, Finset.notMem_empty, not_false_eq_true,
      Finset.coe_empty, Submodule.span_empty, top_ne_bot, and_false,
      ← Set.not_nonempty_iff_eq_empty, Set.image_nonempty, false_or, not_not]
    use {1}
    simp

section MvPolynomial

open MvPolynomial

variable {α R : Type*} [Finite α]

attribute [local instance] MvPolynomial.gradedAlgebra

section Ring

variable {R : Type*} [CommRing R] [IsNoetherianRing R] {I : Ideal (MvPolynomial α R)}

lemma homogSubI_mod_fin (n : ℕ) (I : Ideal (MvPolynomial α R)) :
    Module.Finite R (homogeneousSubmoduleI n I) := by
  rw [Module.Finite.iff_fg]
  exact Submodule.FG.of_le (homogeneousSubmodule_fg _ _ n) inf_le_left

lemma homogSubI_mod_fin' (n : ℕ) (I : Ideal (MvPolynomial α R)) :
    Module.Finite R (Submodule.span R ((homogeneousSubmoduleI n I) : Set (MvPolynomial α R))) := by
  rw [Submodule.span_eq]
  exact homogSubI_mod_fin n I

end Ring

section Field

variable {R : Type*} [Field R] {I : Ideal (MvPolynomial α R)}

private lemma finrank_mem_minDeg (h : IsSingleDegGen I) :
    ∃ S : Finset (MvPolynomial α R), (0 ∉ S ∧ I = Ideal.span S) ∧
    S.card = Module.finrank R (homogeneousSubmoduleI (minDeg I) I) := by
  have := homogSubI_mod_fin' (minDeg I) I
  obtain ⟨S, hsub, hcard, hspan, hlid⟩ := Submodule.exists_finset_span_eq_linearIndepOn R
    (SetLike.coe (homogeneousSubmoduleI (minDeg I) I))
  rw [Submodule.span_eq] at hspan hcard
  use S
  constructor
  · constructor
    · apply LinearIndepOn.zero_notMem_image at hlid
      simpa using hlid
    · rw [isSingleDegGen_iff_eq_span.mp h, ← hspan, Ideal.span, Submodule.span_span_of_tower]
  · rw [hcard]

private theorem mgs_le_finrank (h : IsSingleDegGen I) : minGenSize I ≤
    Module.finrank R (homogeneousSubmoduleI (minDeg I) I) := by
  refine Nat.sInf_le ?_
  simp only [Set.mem_image, Set.mem_ofPred]
  exact finrank_mem_minDeg h

private theorem mgs_ge_finrank (h : IsSingleDegGen I) : minGenSize I ≥
    Module.finrank R (homogeneousSubmoduleI (minDeg I) I) := by
  classical
  have hmgs : minGenSize I ∈ Finset.card ''
      {S : Finset (MvPolynomial α R) | 0 ∉ S ∧ I = Ideal.span (SetLike.coe S)} := by
    refine Nat.sInf_mem ?_
    use Module.finrank R (homogeneousSubmoduleI (minDeg I) I)
    exact finrank_mem_minDeg h
  simp only [Set.mem_image, Set.mem_ofPred_eq] at hmgs
  obtain ⟨S, ⟨hsz, hspan⟩, hcard⟩ := hmgs
  rw [← hcard, ge_iff_le]
  let S' := Finset.image (homogeneousComponent (minDeg I)) S
  have hhcS : ∀ p : S', ∃ q : S, (homogeneousComponent (minDeg I)) q = p.val := by
      intro ⟨p, hp⟩
      rw [Finset.mem_image] at hp
      obtain ⟨q, hq, hqp⟩ := hp
      use ⟨q, hq⟩
  trans S'.card
  · suffices Module.finrank R (homogeneousSubmoduleI (minDeg I) I) ≤ Module.finrank R
        (Submodule.span R (SetLike.coe S')) by
      refine le_trans this ?_
      nth_rw 4 [← Finset.toFinset_coe S']
      exact finrank_span_le_card _
    refine Submodule.finrank_mono ?_
    rw [← homogSubI_span (minDeg I)]
    · exact homogComps_gen_singleDegGen_ideal_finset h hspan
    · intro p hp
      simp only [Finset.coe_image, Set.mem_image, SetLike.mem_coe, S'] at hp
      obtain ⟨x, hx, hp⟩ := hp
      rw [← hp, SetLike.mem_coe, mem_homogeneousSubmodule]
      exact homogeneousComponent_isHomogeneous _ _
  · exact Finset.card_image_le


theorem mgs_eq_finrank (h : IsSingleDegGen I) : minGenSize I =
    Module.finrank R (homogeneousSubmoduleI (minDeg I) I) :=
  antisymm (mgs_le_finrank h) (mgs_ge_finrank h)

lemma mgs_le_mgs {I J : Ideal (MvPolynomial α R)} (hI : IsSingleDegGen I) (hJ : IsSingleDegGen J)
    (h : minDeg I = minDeg J) (hIJ : I ≤ J) : minGenSize I ≤ minGenSize J := by
  rw [mgs_eq_finrank hI, mgs_eq_finrank hJ]
  have := homogSubI_mod_fin (minDeg J) J
  refine Submodule.finrank_mono ?_
  rw [h]
  exact homogSubI_monotone _ hIJ

lemma mgs_lt_mgs {I J : Ideal (MvPolynomial α R)} (hI : IsSingleDegGen I) (hJ : IsSingleDegGen J)
    (h : minDeg I = minDeg J) (hIJ : I < J) : minGenSize I < minGenSize J := by
  rw [mgs_eq_finrank hI, mgs_eq_finrank hJ]
  have := homogSubI_mod_fin (minDeg J) J
  refine Submodule.finrank_lt_finrank_of_lt ?_
  rw [← h]
  exact homogSubI_strictMono (minDeg I) h rfl hI hJ hIJ

end Field

end MvPolynomial
