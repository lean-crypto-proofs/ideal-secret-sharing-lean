/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import BrickellDavenport1991.Dichotomy
public import Mathlib.Combinatorics.Matroid.Circuit

/-!
# Ideal secret sharing schemes come from matroids

The theorem of Brickell and Davenport.
-/

@[expose] public section

namespace BrickellDavenport1991

universe u

/-- A dependence relation with the exchange property, on a finite set, comes from a matroid. -/
theorem exists_matroid_of_exchange {E : Type*} [Finite E] {D : Set E → E → Prop}
    (mem : ∀ {A x}, x ∈ A → D A x) (mono : ∀ {A B x}, D A x → A ⊆ B → D B x)
    (trans : ∀ {A B x}, D B x → (∀ b ∈ B, D A b) → D A x)
    (exchange : ∀ {A x y}, D (insert x A) y → ¬ D A y → D (insert y A) x) :
    ∃ M : Matroid E, M.E = Set.univ ∧ ∀ A x, x ∈ M.closure A ↔ D A x := by
  let I₀ : Set E → Prop := fun I ↦ ∀ e ∈ I, ¬ D (I \ {e}) e
  have insert_indep : ∀ {I x}, I₀ I → ¬ D I x → I₀ (insert x I) := by
    intro I x hI hx e he hD
    have hxI : x ∉ I := fun h ↦ hx (mem h)
    rcases he with rfl | he
    · exact hx (by simpa [Set.insert_sdiff_of_mem, hxI] using hD)
    · have hex : x ∉ ({e} : Set E) := fun h ↦ hxI (Set.mem_singleton_iff.1 h ▸ he)
      rw [Set.insert_sdiff_of_notMem _ hex] at hD
      have := exchange hD (hI e he)
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem he] at this
      exact hx this
  have not_insert : ∀ {I x}, D I x → x ∉ I → ¬ I₀ (insert x I) := by
    intro I x hD hx hI
    exact hI x (Set.mem_insert _ _) (by simpa [Set.insert_sdiff_of_mem, hx] using hD)
  let N : IndepMatroid E := IndepMatroid.ofBdd Set.univ I₀ (by simp [I₀])
    (fun I J hJ hIJ e he hD ↦ hJ e (hIJ he) (mono hD (Set.sdiff_subset_sdiff_left hIJ)))
    (by
      intro I B hI hmax hB
      by_contra! hc
      have span : ∀ x, D B x := by
        intro x
        by_contra hx
        exact hx (mem (hB.le_of_ge (insert_indep hB.prop hx) (Set.subset_insert _ _)
          (Set.mem_insert _ _)))
      have all : ∀ x, D I x := fun x ↦ (trans (span x)) fun b hb ↦ by
        by_cases hbI : b ∈ I
        · exact mem hbI
        · by_contra hbD
          exact hc b ⟨hb, hbI⟩ (insert_indep hI hbD)
      refine hmax ⟨hI, fun J hJ hIJ e he ↦ ?_⟩
      by_contra heI
      exact hJ e he (mono (all e) fun b hb ↦
        ⟨hIJ hb, fun h ↦ heI (Set.mem_singleton_iff.1 h ▸ hb)⟩))
    (fun _ _ ↦ Set.subset_univ _)
    ⟨Nat.card E, fun I _ ↦ by
      rw [← (Set.toFinite I).cast_ncard_eq]
      exact_mod_cast (Set.ncard_le_card I)⟩
  have indep : ∀ I, N.matroid.Indep I ↔ I₀ I := fun I ↦ Iff.rfl
  have closure_indep : ∀ I, I₀ I → ∀ x, x ∈ N.matroid.closure I ↔ D I x := by
    intro I hI x
    rw [((indep I).2 hI).mem_closure_iff', indep]
    constructor
    · rintro ⟨-, h⟩
      by_contra hx
      exact hx (mem (h (insert_indep hI hx)))
    · intro hD
      refine ⟨Set.mem_univ x, fun h ↦ ?_⟩
      by_contra hx
      exact not_insert hD hx h
  refine ⟨N.matroid, rfl, fun A x ↦ ?_⟩
  obtain ⟨I, hI⟩ := N.matroid.exists_isBasis A (Set.subset_univ _)
  have hI₀ := (indep I).1 hI.indep
  rw [← hI.closure_eq_closure, closure_indep I hI₀]
  exact ⟨fun h ↦ mono h hI.subset,
    fun h ↦ trans h fun a ha ↦ (closure_indep I hI₀ a).1 (hI.subset_closure ha)⟩

variable {E : Type*} [Finite E] {K : E → Type*} {C : Set (∀ e, K e)} {s : E} {Γ : Set E → Prop}

/-- **The theorem of Brickell and Davenport.** Take an ideal secret sharing scheme where every
participant is needed. There is exactly one matroid, on the secret and the participants, whose
closure consists of the entries that a group can compute. -/
theorem IsIdeal.existsUnique_matroid (h : IsIdeal C s Γ) (hΓ : Connected s Γ) :
    ∃! M : Matroid E, M.E = Set.univ ∧ ∀ A x, x ∈ M.closure A ↔ Determines C A x := by
  have dich : ∀ A x, Determines C A x ∨ Free C A x := fun A x ↦ by
    simpa using determines_or_free (ι := Unit) (C := fun _ ↦ C) (fun _ ↦ h) hΓ A x
  obtain ⟨M, hM, hcl⟩ := exists_matroid_of_exchange (D := Determines C) .of_mem .mono .trans
    fun {A x y} hD hn ↦ by
      have := h.finite x
      exact (((dich A y).resolve_left hn).exchange
        (by rw [h.card_eq hΓ x, h.card_eq hΓ y]) hD).2
  refine ⟨M, ⟨hM, hcl⟩, fun M' hM' ↦ Matroid.ext_closure fun A ↦ ?_⟩
  ext x
  rw [hM'.2, hcl]

/-- **The matroid depends only on the access structure.** In two ideal schemes with the same access
structure, where every participant is needed, the same groups can compute the same shares. -/
theorem IsIdeal.determines_congr {K K' : E → Type u} {C : Set (∀ e, K e)} {C' : Set (∀ e, K' e)}
    (h : IsIdeal C s Γ) (h' : IsIdeal C' s Γ) (hΓ : Connected s Γ) (A : Set E) (x : E) :
    Determines C A x ↔ Determines C' A x := by
  have nontriv : ∀ {K : E → Type u} {C : Set (∀ e, K e)}, IsIdeal C s Γ → Nontrivial (K x) := by
    intro K C h
    have := h.finite x
    have := h.finite s
    have := h.nontrivial
    have := Fintype.ofFinite (K x)
    have := Fintype.ofFinite (K s)
    have hcard := h.card_eq hΓ x
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
    exact Fintype.one_lt_card_iff_nontrivial.1 (hcard ▸ Fintype.one_lt_card)
  let F : Bool → E → Type u := fun i ↦ i.rec K K'
  let D : ∀ i, Set (∀ e, F i e) := fun i ↦ i.rec C C'
  have hD : ∀ i, IsIdeal (D i) s Γ := fun i ↦ by
    cases i
    · exact h
    · exact h'
  rcases determines_or_free hD hΓ A x with hd | hf
  · exact ⟨fun _ ↦ hd true, fun _ ↦ hd false⟩
  · have := nontriv h
    have := nontriv h'
    exact ⟨fun hd ↦ ((hf false).not_determines h.nonempty hd).elim,
      fun hd ↦ ((hf true).not_determines h'.nonempty hd).elim⟩

/-- The access structure of a matroid: the groups that have the secret `s` in their closure. It is
called the port of the matroid at `s`. -/
def port (M : Matroid E) (s : E) (A : Set E) : Prop := s ∈ M.closure A

/-- The access structure of an ideal scheme where every participant is needed is the port of a
matroid. -/
theorem IsIdeal.exists_port (h : IsIdeal C s Γ) (hΓ : Connected s Γ) :
    ∃ M : Matroid E, M.E = Set.univ ∧ ∀ A, s ∉ A → (Γ A ↔ port M s A) := by
  obtain ⟨M, ⟨hM, hcl⟩, -⟩ := h.existsUnique_matroid hΓ
  exact ⟨M, hM, fun A hs ↦ by rw [port, hcl, h.determines_iff hs]⟩

omit [Finite E] in
/-- The minimal groups that know the secret are the circuits through the secret, without it. -/
theorem minimal_port_iff {M : Matroid E} {A : Set E} (hs : s ∉ A) :
    Minimal (port M s) A ↔ M.IsCircuit (insert s A) := by
  constructor
  · intro h
    obtain ⟨C, hC, hcirc, hsC⟩ := Matroid.exists_isCircuit_of_mem_closure h.prop hs
    have hCA : C \ {s} ⊆ A := fun e he ↦ (hC he.1).resolve_left he.2
    have := h.le_of_le (hcirc.mem_closure_sdiff_singleton_of_mem hsC) hCA
    have hE : insert s A = C := (Set.insert_subset hsC fun e he ↦ (this he).1).antisymm hC
    rwa [hE]
  · intro h
    have hsA := h.mem_closure_sdiff_singleton_of_mem (Set.mem_insert s A)
    rw [Set.insert_sdiff_self_of_notMem hs] at hsA
    refine ⟨hsA, fun B hB hBA e he ↦ ?_⟩
    obtain ⟨C, hC, hcirc, hsC⟩ := Matroid.exists_isCircuit_of_mem_closure hB fun h ↦ hs (hBA h)
    have hE := hcirc.eq_of_subset_isCircuit h (hC.trans (Set.insert_subset_insert hBA))
    exact (hC (hE ▸ Set.mem_insert_of_mem s he)).resolve_left fun h ↦ hs (h ▸ he)

end BrickellDavenport1991
