/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import BrickellDavenport1991.Scheme
public import Mathlib.Data.Set.Finite.Lattice

/-!
# In an ideal scheme, a share is determined or free

This is the main step. Given the shares of a group, any other share is either determined, or can
still have every value. Which of the two happens depends only on the access structure. To prove this
at the same time, everything is stated for a family of schemes with the same access structure.
-/

@[expose] public section

namespace BrickellDavenport1991

variable {E : Type*} {ι : Type*} {K : ι → E → Type*} {C : ∀ i, Set (∀ e, K i e)} {s : E}
  {Γ : Set E → Prop} {A B Y : Set E} {x y : E}

/-- If each column of `Y` is free given `A` and the rest of `Y`, the entries in `Y` can be chosen
together: some row agrees with `c'` on `A` and with `c` on `Y`. -/
theorem exists_row {K : E → Type*} {C : Set (∀ e, K e)} (hYf : Y.Finite)
    (hY : ∀ k ∈ Y, Free C ((A ∪ Y) \ {k}) k) (hAY : Disjoint A Y) {c c' : ∀ e, K e} (hc' : c' ∈ C) :
    ∃ d ∈ C, (∀ e ∈ A, d e = c' e) ∧ ∀ e ∈ Y, d e = c e := by
  suffices ∀ T ⊆ Y, ∃ d ∈ C, (∀ e ∈ A, d e = c' e) ∧ ∀ e ∈ T, d e = c e from this Y subset_rfl
  intro T hT
  induction T, hYf.subset hT using Set.Finite.induction_on with
  | empty => exact ⟨c', hc', fun _ _ ↦ rfl, by simp⟩
  | @insert k T hk _ ih =>
    obtain ⟨d, hd, hA, hT'⟩ := ih fun e he ↦ hT (Set.mem_insert_of_mem _ he)
    have hkY : k ∈ Y := hT (Set.mem_insert _ _)
    obtain ⟨d', hd', h, hk'⟩ := hY k hkY d hd (c k)
    refine ⟨d', hd', fun e he ↦ ?_, fun e he ↦ ?_⟩
    · rw [h e ⟨.inl he, fun h' ↦ Set.disjoint_left.1 hAY he (h' ▸ hkY)⟩, hA e he]
    · rcases he with rfl | he
      · exact hk'
      · rw [h e ⟨.inr (hT (Set.mem_insert_of_mem _ he)), fun h' ↦ hk (h' ▸ he)⟩, hT' e he]

/-- From every nonempty group, one member can be removed whose share is, given the others,
determined in all the schemes or free in all of them. -/
theorem exists_mem_determines_or_free [Finite E] (h : ∀ i, IsIdeal (C i) s Γ) (hΓ : Connected s Γ)
    (hA : A.Nonempty) : ∃ a ∈ A,
      (∀ i, Determines (C i) (A \ {a}) a) ∨ ∀ i, Free (C i) (A \ {a}) a := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · obtain ⟨a, ha⟩ := hA
    exact ⟨a, ha, .inl fun i ↦ (hι.false i).elim⟩
  have mono : ∀ {A B : Set E}, s ∉ B → A ⊆ B → Γ A → Γ B := fun hs hAB ↦ (h i₀).mono hs hAB
  by_cases hs : s ∈ A
  · -- The secret itself.
    refine ⟨s, hs, ?_⟩
    by_cases hA' : Γ (A \ {s})
    · exact .inl fun i ↦ (h i).reconstruct _ (by simp) hA'
    · exact .inr fun i ↦ (h i).private' _ (by simp) hA'
  by_cases hΓA : Γ A
  · by_cases hp : ∃ a ∈ A, ¬ Γ (A \ {a})
    · -- A participant that the group needs.
      obtain ⟨a, ha, hp⟩ := hp
      refine ⟨a, ha, .inr fun i ↦ ((h i).pivot (fun e ↦ hs (e ▸ ha)) (by simp [hs]) hp ?_).1⟩
      rwa [Set.insert_sdiff_singleton, Set.insert_eq_of_mem ha]
    · -- Nobody is needed. Take a participant of a minimal group.
      push Not at hp
      obtain ⟨A', hA'A, hmin⟩ := (Set.toFinite {B | Γ B}).exists_le_minimal hΓA
      have hs' : s ∉ A' := fun e ↦ hs (hA'A e)
      obtain ⟨a, ha⟩ : A'.Nonempty := by
        by_contra he
        rw [Set.not_nonempty_iff_eq_empty] at he
        obtain ⟨a, ha⟩ := hA
        obtain ⟨B, hsB, hB, -⟩ := hΓ a fun e ↦ hs (e ▸ ha)
        exact hB (mono hsB (Set.empty_subset _) (he ▸ hmin.prop))
      have hn : ¬ Γ (A' \ {a}) := fun hn ↦ (hmin.le_of_le hn Set.sdiff_subset ha).2 rfl
      refine ⟨a, hA'A ha, .inl fun i ↦ ?_⟩
      refine ((h i).pivot (fun e ↦ hs' (e ▸ ha)) (by simp [hs']) hn ?_).2.trans fun b hb ↦ ?_
      · rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem ha]
        exact hmin.prop
      · rcases hb with rfl | hb
        · exact (h i).reconstruct _ (fun e ↦ hs e.1) (hp a (hA'A ha))
        · exact .of_mem ⟨hA'A hb.1, hb.2⟩
  · -- The group does not know the secret. Add as few participants as possible, so that they learn
    -- nothing with some of its members, but know the secret with all of them.
    let S : Set (Set E) := {B | s ∉ B ∧ ¬ Γ B ∧ Γ (A ∪ B)}
    have hS : S.Nonempty := by
      obtain ⟨a, ha⟩ := hA
      obtain ⟨B, hsB, hB, hB'⟩ := hΓ a fun e ↦ hs (e ▸ ha)
      exact ⟨B, hsB, hB, mono (by simp [hs, hsB])
        (Set.insert_subset (.inl ha) Set.subset_union_right) hB'⟩
    obtain ⟨B₀, hB₀, hmin⟩ := (Set.toFinite S).exists_minimalFor (fun B ↦ (B \ A).ncard) S hS
    obtain ⟨B, hB₀B, hmax⟩ := (Set.toFinite {B | ¬ Γ B ∧ B ⊆ A ∪ B₀}).exists_le_maximal
      (show B₀ ∈ {B | ¬ Γ B ∧ B ⊆ A ∪ B₀} from ⟨hB₀.2.1, Set.subset_union_right⟩)
    have hsU : s ∉ A ∪ B₀ := by simp [hs, hB₀.1]
    have hsB : s ∉ B := fun e ↦ hsU (hmax.prop.2 e)
    have hU : A ∪ B = A ∪ B₀ := (Set.union_subset Set.subset_union_left hmax.prop.2).antisymm
      (Set.union_subset_union_right _ hB₀B)
    have hBA : B \ A = B₀ \ A := by
      ext e
      constructor
      · rintro ⟨h₁, h₂⟩
        exact ⟨(hmax.prop.2 h₁).resolve_left h₂, h₂⟩
      · exact fun h' ↦ ⟨hB₀B h'.1, h'.2⟩
    have hΓU : Γ (A ∪ B) := hU ▸ hB₀.2.2
    -- The added participants are all needed.
    have need : ∀ k ∈ B \ A, ¬ Γ ((A ∪ B) \ {k}) := by
      intro k hk hn
      have hm : B \ {k} ∈ S := by
        refine ⟨fun e ↦ hsB e.1, fun e ↦ hmax.prop.1 (mono hsB Set.sdiff_subset e),
          mono (by simp [hs, hsB]) ?_ hn⟩
        rintro e ⟨he | he, hek⟩
        · exact .inl he
        · exact .inr ⟨he, hek⟩
      have hlt : ((B \ {k}) \ A).ncard < (B₀ \ A).ncard := by
        rw [← hBA]
        exact Set.ncard_lt_ncard ⟨fun e he ↦ ⟨he.1.1, he.2⟩, fun h' ↦ (h' hk).1.2 rfl⟩
      exact absurd (hmin hm hlt.le) (not_le.2 hlt)
    obtain ⟨a, haA, haB⟩ : ∃ a ∈ A, a ∉ B := by
      by_contra! hc
      exact hmax.prop.1 (Set.union_eq_self_of_subset_left hc ▸ hΓU)
    have has : a ≠ s := fun e ↦ hs (e ▸ haA)
    have haΓ : Γ (insert a B) := by
      by_contra hc
      exact haB (hmax.le_of_ge ⟨hc, Set.insert_subset (.inl haA) hmax.prop.2⟩
        (Set.subset_insert _ _) (Set.mem_insert _ _))
    refine ⟨a, haA, ?_⟩
    by_cases hd : Γ ((A ∪ B) \ {a})
    · -- Together with the added participants, the others determine the share of `a`.
      refine .inl fun i c hc c' hc' e ↦ ?_
      have hdet : Determines (C i) ((A ∪ B) \ {a}) a := by
        refine ((h i).pivot has hsB hmax.prop.1 haΓ).2.trans fun b hb ↦ ?_
        rcases hb with rfl | hb
        · exact (h i).reconstruct _ (by simp [hs, hsB]) hd
        · exact .of_mem ⟨.inr hb, fun e ↦ haB (e ▸ hb)⟩
      obtain ⟨d, hdC, hdA, hdB⟩ := exists_row (C := C i) (A := A) (Y := B \ A) (c := c)
        (Set.toFinite _) (fun k hk ↦ by
          rw [Set.union_sdiff_self]
          refine ((h i).pivot (fun e ↦ hsB (e ▸ hk.1)) (by simp [hs, hsB]) (need k hk) ?_).1
          rwa [Set.insert_sdiff_singleton, Set.insert_eq_of_mem (Set.mem_union_right _ hk.1)])
        Set.disjoint_sdiff_right hc'
      rw [← hdA a haA]
      refine (hdet d hdC c hc fun b hb ↦ ?_).symm
      by_cases hbA : b ∈ A
      · rw [hdA b hbA, e b ⟨hbA, hb.2⟩]
      · exact hdB b ⟨hb.1.resolve_left hbA, hbA⟩
    · refine .inr fun i ↦ Free.mono ((h i).pivot has (by simp [hs, hsB]) hd ?_).1
        (Set.sdiff_subset_sdiff_left Set.subset_union_left)
      rwa [Set.insert_sdiff_singleton, Set.insert_eq_of_mem (Set.mem_union_left _ haA)]

/-- **A share is determined or free.** Let some ideal schemes have the same access structure, where
every participant is needed. Given the entries in the columns `A`, the entry in column `x` is
determined in all the schemes, or can have every value in all of them. -/
theorem determines_or_free [Finite E] (h : ∀ i, IsIdeal (C i) s Γ) (hΓ : Connected s Γ) (A : Set E)
    (x : E) : (∀ i, Determines (C i) A x) ∨ ∀ i, Free (C i) A x := by
  induction hn : A.ncard using Nat.strong_induction_on generalizing A x with
  | _ n ih =>
  subst hn
  by_cases hx : x ∈ A
  · exact .inl fun i ↦ .of_mem hx
  have hcard : ∀ i x y, Nat.card (K i x) ≤ Nat.card (K i y) := fun i x y ↦ by
    rw [(h i).card_eq hΓ x, (h i).card_eq hΓ y]
  obtain ⟨a, ha, hstep⟩ := exists_mem_determines_or_free h hΓ (Set.insert_nonempty x A)
  by_cases hax : a = x
  · subst hax
    simpa [Set.insert_sdiff_of_mem, hx] using hstep
  have haA : a ∈ A := ha.resolve_left hax
  -- Compare `a` and `x`, given the rest of the group.
  have hlt : (A \ {a}).ncard < A.ncard := Set.ncard_sdiff_singleton_lt_of_mem haA
  have e₁ : insert x A \ {a} = insert x (A \ {a}) :=
    Set.insert_sdiff_of_notMem _ (by simpa using Ne.symm hax)
  have e₂ : insert a (A \ {a}) = A := by
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem haA]
  rw [e₁] at hstep
  rcases ih _ hlt (A \ {a}) x rfl with hx' | hx'
  · exact .inl fun i ↦ (hx' i).mono Set.sdiff_subset
  rcases hstep with hstep | hstep
  · rcases ih _ hlt (A \ {a}) a rfl with ha' | ha'
    · refine .inr fun i c hc k ↦ ?_
      obtain ⟨d, hd, e, hk⟩ := hx' i c hc k
      refine ⟨d, hd, fun b hb ↦ ?_, hk⟩
      by_cases hba : b = a
      · subst hba
        exact ha' i d hd c hc e
      · exact e b ⟨hb, hba⟩
    · refine .inl fun i ↦ ?_
      have := (h i).finite x
      exact e₂ ▸ ((ha' i).exchange (hcard i x a) (hstep i)).2
  · refine .inr fun i c hc k ↦ ?_
    obtain ⟨d, hd, e, hk⟩ := hx' i c hc k
    obtain ⟨d', hd', e', hk'⟩ := hstep i d hd (c a)
    refine ⟨d', hd', fun b hb ↦ ?_, by rw [e' x (Set.mem_insert _ _), hk]⟩
    by_cases hba : b = a
    · rw [hba, hk']
    · rw [e' b (.inr ⟨hb, hba⟩), e b ⟨hb, hba⟩]

end BrickellDavenport1991
