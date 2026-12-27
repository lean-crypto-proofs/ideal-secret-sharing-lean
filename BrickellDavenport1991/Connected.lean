/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import BrickellDavenport1991.Matroid

/-!
# The matroid of an ideal scheme is connected

The first theorem as printed: the sets with a dependency are the dependent sets of a connected
matroid.
-/

@[expose] public section

namespace BrickellDavenport1991

open Set

/-- If circuits through `a` and `b` meet, some circuit goes through both. This is Proposition 4.1.2
of Oxley's *Matroid Theory*. -/
theorem exists_isCircuit_of_inter {E : Type*} [Finite E] {M : Matroid E} {a b : E} {C₁ C₂ : Set E}
    (h₁ : M.IsCircuit C₁) (h₂ : M.IsCircuit C₂) (ha : a ∈ C₁) (hb : b ∈ C₂)
    (hne : (C₁ ∩ C₂).Nonempty) : ∃ C, M.IsCircuit C ∧ a ∈ C ∧ b ∈ C := by
  induction hn : (C₁ ∪ C₂).ncard using Nat.strong_induction_on generalizing C₁ C₂ with
  | _ n ih =>
  subst hn
  by_contra! hc
  have hbC₁ : b ∉ C₁ := hc C₁ h₁ ha
  have haC₂ : a ∉ C₂ := fun h ↦ hc C₂ h₂ h hb
  obtain ⟨e, he₁, he₂⟩ := hne
  obtain ⟨C₃, hC₃, h₃, ha₃⟩ := h₁.strong_elimination h₂ he₁ he₂ ha haC₂
  -- `C₃` has a point `f` outside `C₁`, since it is not inside `C₁`.
  obtain ⟨f, hf₃, hf₁⟩ : ∃ f ∈ C₃, f ∉ C₁ := by
    by_contra! hs
    exact (hC₃ ((h₃.eq_of_subset_isCircuit h₁ hs) ▸ he₁)).2 rfl
  have hf₂ : f ∈ C₂ := (hC₃ hf₃).1.resolve_left hf₁
  obtain ⟨C₄, hC₄, h₄, hb₄⟩ := h₂.strong_elimination h₃ hf₂ hf₃ hb (hc C₃ h₃ ha₃)
  -- `C₄` has a point outside `C₂`, which is in `C₁`.
  obtain ⟨g, hg₄, hg₂⟩ : ∃ g ∈ C₄, g ∉ C₂ := by
    by_contra! hs
    exact (hC₄ ((h₄.eq_of_subset_isCircuit h₂ hs) ▸ hf₂)).2 rfl
  have hsub : C₄ ⊆ C₁ ∪ C₂ := fun x hx ↦ (hC₄ hx).1.elim .inr fun h ↦ (hC₃ h).1
  have hg₁ : g ∈ C₁ := (hsub hg₄).resolve_right hg₂
  obtain ⟨C, hC, h⟩ := ih _ (ncard_lt_ncard ⟨union_subset subset_union_left hsub, fun h ↦ by
    rcases h (.inr hf₂) with h | h
    · exact hf₁ h
    · exact (hC₄ h).2 rfl⟩) h₁ h₄ ha hb₄ ⟨g, hg₁, hg₄⟩ rfl
  exact hc C hC h.1 h.2

variable {E : Type*} {K : E → Type*} {C : Set (∀ e, K e)} {s : E} {Γ : Set E → Prop}

/-- **Theorem 1.** Take an ideal scheme where every participant is needed. The groups where some
share is determined by the others are the dependent sets of a connected matroid. -/
theorem IsIdeal.exists_connected_matroid [Finite E] (h : IsIdeal C s Γ) (hΓ : Connected s Γ) :
    ∃ M : Matroid E, M.E = univ ∧ (∀ A, M.Dep A ↔ ∃ y ∈ A, Determines C (A \ {y}) y) ∧
      ∀ a b, a ≠ b → ∃ D, M.IsCircuit D ∧ a ∈ D ∧ b ∈ D := by
  obtain ⟨M, ⟨hM, hcl⟩, -⟩ := h.existsUnique_matroid hΓ
  have key : ∀ x, x ≠ s → ∃ D, M.IsCircuit D ∧ x ∈ D ∧ s ∈ D := by
    intro x hx
    obtain ⟨A, hs, hA, hA'⟩ := hΓ x hx
    have hs' : s ∉ insert x A := by simp [hs, hx.symm]
    obtain ⟨D, hD, hcirc, hsD⟩ := Matroid.exists_isCircuit_of_mem_closure
      ((hcl _ _).2 (h.reconstruct _ hs' hA')) hs'
    refine ⟨D, hcirc, ?_, hsD⟩
    by_contra hxD
    refine hA ((h.determines_iff hs).1 ((hcl _ _).1 ?_))
    refine M.closure_subset_closure ?_ (hcirc.mem_closure_sdiff_singleton_of_mem hsD)
    rintro e ⟨he, hes⟩
    exact ((hD he).resolve_left hes).resolve_left fun h' ↦ hxD (h' ▸ he)
  refine ⟨M, hM, fun A ↦ ?_, fun a b hab ↦ ?_⟩
  · have hA : A ⊆ M.E := hM ▸ subset_univ A
    rw [← M.not_indep_iff hA, M.indep_iff_forall_notMem_closure_sdiff hA]
    simp [hcl]
  · by_cases ha : a = s
    · obtain ⟨D, hD, hb, hs⟩ := key b fun hb ↦ hab (ha.trans hb.symm)
      exact ⟨D, hD, ha ▸ hs, hb⟩
    by_cases hb : b = s
    · obtain ⟨D, hD, ha', hs⟩ := key a ha
      exact ⟨D, hD, ha', hb ▸ hs⟩
    obtain ⟨D₁, h₁, ha₁, hs₁⟩ := key a ha
    obtain ⟨D₂, h₂, hb₂, hs₂⟩ := key b hb
    exact exists_isCircuit_of_inter h₁ h₂ ha₁ hb₂ ⟨s, hs₁, hs₂⟩

/-- In the port of a connected matroid every participant is needed. -/
theorem connected_port {M : Matroid E} (hM : ∀ x, x ≠ s → ∃ D, M.IsCircuit D ∧ x ∈ D ∧ s ∈ D) :
    Connected s (port M s) := by
  intro x hx
  obtain ⟨D, hD, hxD, hsD⟩ := hM x hx
  refine ⟨(D \ {x}) \ {s}, by simp, ?_, ?_⟩
  · exact (hD.sdiff_singleton_indep hxD).notMem_closure_sdiff_of_mem ⟨hsD, hx.symm⟩
  · refine M.closure_subset_closure ?_ (hD.mem_closure_sdiff_singleton_of_mem hsD)
    rintro e ⟨he, hes⟩
    by_cases hex : e = x
    · exact .inl hex
    · exact .inr ⟨⟨he, hex⟩, hes⟩

end BrickellDavenport1991
