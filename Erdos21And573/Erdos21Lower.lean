/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

@[expose] public section

open Filter

namespace Erdos21

/-- An Erdős–Lovász family of order `n`: an intersecting family of `n`-sets such that every set
of size at most `n - 1` is disjoint from some member. -/
def IsErdosLovaszFamily (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  (∀ A ∈ F, A.card = n) ∧ (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) ∧
    ∀ S : Finset ℕ, S.card ≤ n - 1 → ∃ A ∈ F, Disjoint S A

/-- `f n` is the minimal size of an Erdős–Lovász family of order `n`. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily n F ∧ F.card = m}

private lemma disjoint_iff_disjoint_inter_biUnion {F : Finset (Finset ℕ)} {S A : Finset ℕ}
    (hA : A ∈ F) :
    Disjoint S A ↔ Disjoint (S ∩ F.biUnion id) A := by
  constructor
  · intro h
    exact h.mono_left Finset.inter_subset_left
  · intro h
    rw [Finset.disjoint_left] at h ⊢
    intro x hxS hxA
    exact h (Finset.mem_inter.mpr ⟨hxS, Finset.mem_biUnion.mpr ⟨A, hA, hxA⟩⟩) hxA

private lemma isErdosLovaszFamily_iff_powerset (n : ℕ) (F : Finset (Finset ℕ)) :
    IsErdosLovaszFamily n F ↔
      (∀ A ∈ F, A.card = n) ∧ (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) ∧
        ∀ S ∈ (F.biUnion id).powerset, S.card ≤ n - 1 → ∃ A ∈ F, S ∩ A = ∅ := by
  unfold IsErdosLovaszFamily
  constructor
  · rintro ⟨hcard, hinter, hcov⟩
    refine ⟨hcard, hinter, fun S _ hScard => ?_⟩
    obtain ⟨A, hA, hdisj⟩ := hcov S hScard
    exact ⟨A, hA, Finset.disjoint_iff_inter_eq_empty.mp hdisj⟩
  · rintro ⟨hcard, hinter, hcov⟩
    refine ⟨hcard, hinter, fun S hScard => ?_⟩
    have hsub : S ∩ F.biUnion id ∈ (F.biUnion id).powerset :=
      Finset.mem_powerset.mpr Finset.inter_subset_right
    have hcard' : (S ∩ F.biUnion id).card ≤ n - 1 :=
      (Finset.card_le_card Finset.inter_subset_left).trans hScard
    obtain ⟨A, hA, hdisj⟩ := hcov (S ∩ F.biUnion id) hsub hcard'
    exact ⟨A, hA, (disjoint_iff_disjoint_inter_biUnion hA).mpr
      (Finset.disjoint_iff_inter_eq_empty.mpr hdisj)⟩

/-! ## Core Combinatorial Helpers (Degree, Covers, Double Counting) -/

private def deg (F : Finset (Finset ℕ)) (v : ℕ) : ℕ :=
  (F.filter (v ∈ ·)).card

private def avoid (F : Finset (Finset ℕ)) (v : ℕ) : Finset (Finset ℕ) :=
  F.filter (v ∉ ·)

private def HitsAll (S : Finset ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, (S ∩ A).Nonempty

private lemma sum_const_nat_eq {α : Type*} (s : Finset α) (c : ℕ) :
    ∑ _x ∈ s, c = s.card * c := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s h ih =>
    rw [Finset.sum_cons, ih, Finset.card_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private lemma card_filter_eq_sum_ite {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by
  rw [← Finset.sum_filter, sum_const_nat_eq, mul_one]

private lemma card_filter_add_card_filter_not {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h hn => hn h),
    Finset.filter_union_filter_not_eq]

private lemma deg_add_avoid_card (F : Finset (Finset ℕ)) (v : ℕ) :
    deg F v + (avoid F v).card = F.card :=
  card_filter_add_card_filter_not F (fun A => v ∈ A)

private lemma exists_superset_subset_card_eq {S U : Finset ℕ} {k : ℕ}
    (hsub : S ⊆ U) (hSk : S.card ≤ k) (hkU : k ≤ U.card) :
    ∃ T, S ⊆ T ∧ T ⊆ U ∧ T.card = k := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hSk
  induction d generalizing S with
  | zero => exact ⟨S, Finset.Subset.rfl, hsub, by omega⟩
  | succ d ih =>
    have hne : (U \ S).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
      omega
    obtain ⟨x, hx⟩ := hne
    have hxU : x ∈ U := (Finset.mem_sdiff.mp hx).1
    have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
    have hsub' : insert x S ⊆ U := Finset.insert_subset hxU hsub
    have hcard' : (insert x S).card = S.card + 1 := Finset.card_insert_of_notMem hxS
    obtain ⟨T, hST, hTU, hTk⟩ := ih hsub' (by omega) (by omega)
    exact ⟨T, (Finset.subset_insert x S).trans hST, hTU, hTk⟩

private lemma not_hitsAll_of_isErdosLovaszFamily {n : ℕ} {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily n F) {S : Finset ℕ} (hS : S.card ≤ n - 1)
    (hHit : HitsAll S F) : False := by
  obtain ⟨A, hA, hdisj⟩ := hF.2.2 S hS
  obtain ⟨x, hx⟩ := hHit A hA
  exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2

private lemma hitsAll_insert_of_avoid {F : Finset (Finset ℕ)} {v : ℕ} {C : Finset ℕ}
    (hC : HitsAll C (avoid F v)) : HitsAll (insert v C) F := by
  intro A hA
  by_cases hv : v ∈ A
  · exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_insert_self v C, hv⟩⟩
  · have hA' : A ∈ avoid F v := Finset.mem_filter.mpr ⟨hA, hv⟩
    obtain ⟨y, hy⟩ := hC A hA'
    exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).1,
      (Finset.mem_inter.mp hy).2⟩⟩

private lemma exists_cover_of_intersecting :
    ∀ k : ℕ, ∀ G : Finset (Finset ℕ),
      (∀ A ∈ G, ∀ B ∈ G, (A ∩ B).Nonempty) →
      (∀ A ∈ G, A.Nonempty) →
      G.card ≤ 2 * k →
      ∃ C : Finset ℕ, C.card ≤ k ∧ HitsAll C G := by
  intro k
  induction k with
  | zero =>
    intro G _ _ hle
    have hG : G = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    refine ⟨∅, le_rfl, ?_⟩
    intro A hA
    simp [hG] at hA
  | succ k ih =>
    intro G hInt hNE hle
    rcases G.eq_empty_or_nonempty with hG0 | ⟨A, hA⟩
    · refine ⟨∅, Nat.zero_le _, ?_⟩
      intro A hA
      simp [hG0] at hA
    · rcases (G.erase A).eq_empty_or_nonempty with hG1 | ⟨B, hB'⟩
      · obtain ⟨x, hxA⟩ := hNE A hA
        refine ⟨{x}, by simp, ?_⟩
        intro E hE
        by_cases hEA : E = A
        · subst hEA
          exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self x, hxA⟩⟩
        · exfalso
          have hmem : E ∈ G.erase A := Finset.mem_erase.mpr ⟨hEA, hE⟩
          simp [hG1] at hmem
      · have hBA : B ≠ A := (Finset.mem_erase.mp hB').1
        have hB : B ∈ G := (Finset.mem_erase.mp hB').2
        obtain ⟨x, hxAB⟩ := hInt A hA B hB
        have hxA : x ∈ A := (Finset.mem_inter.mp hxAB).1
        have hxB : x ∈ B := (Finset.mem_inter.mp hxAB).2
        let G' := (G.erase A).erase B
        have hG'sub : G' ⊆ G := (Finset.erase_subset B _).trans (Finset.erase_subset A G)
        have hG'card : G'.card ≤ 2 * k := by
          have h1 : (G.erase A).card = G.card - 1 := Finset.card_erase_of_mem hA
          have h2 : G'.card = (G.erase A).card - 1 := Finset.card_erase_of_mem hB'
          omega
        obtain ⟨C, hCcard, hChit⟩ := ih G'
          (fun X hX Y hY => hInt X (hG'sub hX) Y (hG'sub hY))
          (fun X hX => hNE X (hG'sub hX))
          hG'card
        refine ⟨insert x C, ?_, ?_⟩
        · exact (Finset.card_insert_le x C).trans (Nat.succ_le_succ hCcard)
        · intro E hE
          by_cases hEA : E = A
          · subst hEA
            exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_insert_self x C, hxA⟩⟩
          · by_cases hEB : E = B
            · subst hEB
              exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_insert_self x C, hxB⟩⟩
            · have hEG' : E ∈ G' :=
                Finset.mem_erase.mpr ⟨hEB, Finset.mem_erase.mpr ⟨hEA, hE⟩⟩
              obtain ⟨y, hy⟩ := hChit E hEG'
              exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).1,
                (Finset.mem_inter.mp hy).2⟩⟩

private lemma two_le_deg_of_isErdosLovaszFamily {n : ℕ} (hn : 2 ≤ n) {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily n F) {v : ℕ} (hv : v ∈ F.biUnion id) :
    2 ≤ deg F v := by
  obtain ⟨A, hAF, hvA⟩ := Finset.mem_biUnion.mp hv
  simp only [id_eq] at hvA
  by_contra hlt
  have huniq : ∀ B ∈ F, v ∈ B → B = A := by
    intro B hBF hvB
    by_contra hBA
    have hsub : ({A, B} : Finset (Finset ℕ)) ⊆ F.filter (v ∈ ·) := by
      intro X hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hAF, hvA⟩
      · exact Finset.mem_filter.mpr ⟨hBF, hvB⟩
    have h2 : 2 ≤ deg F v := by
      have hc : ({A, B} : Finset (Finset ℕ)).card = 2 := Finset.card_pair (Ne.symm hBA)
      exact hc ▸ Finset.card_le_card hsub
    exact hlt h2
  let S := A.erase v
  have hScard : S.card = n - 1 := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem hvA, hF.1 A hAF]
  have hHit : HitsAll S F := by
    intro B hBF
    by_cases hBA : B = A
    · rw [hBA]
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨y, hyS⟩ := hSne
      exact ⟨y, Finset.mem_inter.mpr ⟨hyS, Finset.erase_subset v A hyS⟩⟩
    · have hvB : v ∉ B := fun hvB => hBA (huniq B hBF hvB)
      obtain ⟨y, hy⟩ := hF.2.1 A hAF B hBF
      have hyA : y ∈ A := (Finset.mem_inter.mp hy).1
      have hyB : y ∈ B := (Finset.mem_inter.mp hy).2
      have hyv : y ≠ v := fun h => hvB (h ▸ hyB)
      exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hyv, hyA⟩, hyB⟩⟩
  exact not_hitsAll_of_isErdosLovaszFamily hF (by omega) hHit

private lemma sum_deg_eq {n : ℕ} {F : Finset (Finset ℕ)} (hU : ∀ A ∈ F, A.card = n) :
    ∑ v ∈ F.biUnion id, deg F v = n * F.card := by
  have h1 : ∑ v ∈ F.biUnion id, deg F v =
      ∑ v ∈ F.biUnion id, ∑ A ∈ F, if v ∈ A then 1 else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    exact card_filter_eq_sum_ite F (v ∈ ·)
  rw [h1, Finset.sum_comm]
  have h2 : ∀ A ∈ F, (∑ v ∈ F.biUnion id, if v ∈ A then 1 else 0) = n := by
    intro A hA
    rw [← card_filter_eq_sum_ite]
    have hfilt : (F.biUnion id).filter (· ∈ A) = A := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_biUnion, id_eq, and_iff_right_iff_imp]
      intro hxA
      exact ⟨A, hA, hxA⟩
    rw [hfilt, hU A hA]
  rw [Finset.sum_congr rfl h2, sum_const_nat_eq, mul_comm]

private lemma sum_deg_sub_one_ge {F : Finset (Finset ℕ)}
    (hInt : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) {A : Finset ℕ} (hA : A ∈ F) :
    F.card - 1 ≤ ∑ v ∈ A, (deg F v - 1) := by
  have h1 : ∑ v ∈ A, (deg F v - 1) =
      ∑ v ∈ A, ∑ B ∈ F.erase A, if v ∈ B then 1 else 0 := by
    refine Finset.sum_congr rfl fun v hvA => ?_
    rw [← card_filter_eq_sum_ite]
    have heq : (F.erase A).filter (v ∈ ·) = (F.filter (v ∈ ·)).erase A := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hA, hvA⟩)]
    rfl
  rw [h1, Finset.sum_comm]
  have h2 : ∑ _B ∈ F.erase A, 1 ≤ ∑ B ∈ F.erase A, ∑ v ∈ A, if v ∈ B then 1 else 0 := by
    refine Finset.sum_le_sum fun B hB => ?_
    rw [← card_filter_eq_sum_ite]
    obtain ⟨x, hx⟩ := hInt A hA B (Finset.mem_of_mem_erase hB)
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr (Finset.mem_inter.mp hx)⟩
  simpa [Finset.card_erase_of_mem hA] using h2

private lemma exists_deg_ge_three {n : ℕ} {F : Finset (Finset ℕ)}
    (hU : ∀ A ∈ F, A.card = n)
    (hInt : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty)
    (hcard : n + 2 ≤ F.card) :
    ∃ v ∈ F.biUnion id, 3 ≤ deg F v := by
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨A, hA⟩ := hFne
  by_contra hno
  push Not at hno
  have hle : ∑ v ∈ A, (deg F v - 1) ≤ ∑ _v ∈ A, 1 := by
    refine Finset.sum_le_sum fun v hvA => ?_
    have hv : v ∈ F.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, hvA⟩
    have := hno v hv
    omega
  have hge := sum_deg_sub_one_ge hInt hA
  have hsum1 : ∑ _v ∈ A, 1 = n := by simp [hU A hA]
  omega

private lemma double_count_pairs {F : Finset (Finset ℕ)}
    (hInt : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) :
    F.card * (F.card - 1) ≤ ∑ v ∈ F.biUnion id, deg F v * (deg F v - 1) := by
  have h1 : F.card * (F.card - 1) ≤ ∑ A ∈ F, ∑ v ∈ A, (deg F v - 1) := by
    calc F.card * (F.card - 1)
        = ∑ _A ∈ F, (F.card - 1) := by simp
      _ ≤ ∑ A ∈ F, ∑ v ∈ A, (deg F v - 1) :=
          Finset.sum_le_sum fun A hA => sum_deg_sub_one_ge hInt hA
  have h2 : ∑ A ∈ F, ∑ v ∈ A, (deg F v - 1) =
      ∑ v ∈ F.biUnion id, deg F v * (deg F v - 1) := by
    have hAeq : ∀ A ∈ F,
        ∑ v ∈ A, (deg F v - 1) =
          ∑ v ∈ F.biUnion id, if v ∈ A then deg F v - 1 else 0 := by
      intro A hA
      rw [← Finset.sum_filter]
      have hfilt : (F.biUnion id).filter (· ∈ A) = A := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_biUnion, id_eq, and_iff_right_iff_imp]
        intro hxA
        exact ⟨A, hA, hxA⟩
      rw [hfilt]
    rw [Finset.sum_congr rfl hAeq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter, sum_const_nat_eq]
    rfl
  omega

private lemma exists_cover_two_step (G : Finset (Finset ℕ))
    (hNE : ∀ A ∈ G, A.Nonempty)
    (hInt : ∀ A ∈ G, ∀ B ∈ G, (A ∩ B).Nonempty) :
    ∃ C : Finset ℕ, 2 * C.card ≤ G.card + 1 ∧ HitsAll C G := by
  obtain ⟨m, hm⟩ : ∃ m, G.card = m := ⟨G.card, rfl⟩
  induction m using Nat.strong_induction_on generalizing G with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · have hG : G = ∅ := Finset.card_eq_zero.mp hm
      subst hG; exact ⟨∅, by simp, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
    · by_cases hm1 : m = 1
      · subst hm1
        obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp hm
        obtain ⟨x, hx⟩ := hNE A (Finset.mem_singleton_self A)
        refine ⟨{x}, by simp, fun B hB => ?_⟩
        rw [Finset.mem_singleton.mp hB]
        exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self x, hx⟩⟩
      · have hgt1 : 1 < G.card := by omega
        obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp hgt1
        obtain ⟨x, hx⟩ := hInt A hA B hB
        have hxA : x ∈ A := (Finset.mem_inter.mp hx).1
        have hxB : x ∈ B := (Finset.mem_inter.mp hx).2
        have hdeg2 : 2 ≤ deg G x := by
          have hsub : ({A, B} : Finset (Finset ℕ)) ⊆ G.filter (x ∈ ·) := by
            intro E hE
            simp only [Finset.mem_insert, Finset.mem_singleton] at hE
            rcases hE with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hA, hxA⟩
            · exact Finset.mem_filter.mpr ⟨hB, hxB⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_pair hAB] at hle
          exact hle
        have hav_lt : (avoid G x).card < m := by
          have := deg_add_avoid_card G x; omega
        have hav_le : (avoid G x).card + 2 ≤ m := by
          have := deg_add_avoid_card G x; omega
        obtain ⟨C', hC'card, hC'hit⟩ := ih (avoid G x).card hav_lt (avoid G x)
          (fun E hE => hNE E (Finset.mem_filter.mp hE).1)
          (fun E1 hE1 E2 hE2 =>
            hInt E1 (Finset.mem_filter.mp hE1).1 E2 (Finset.mem_filter.mp hE2).1)
          rfl
        refine ⟨insert x C', ?_, hitsAll_insert_of_avoid hC'hit⟩
        have hins : (insert x C').card ≤ C'.card + 1 := Finset.card_insert_le x C'
        omega

private lemma card_le_of_max_deg_le {n d : ℕ} {G : Finset (Finset ℕ)} {A₀ : Finset ℕ}
    (hUnif : ∀ A ∈ G, A.card = n)
    (hInt : ∀ A ∈ G, ∀ B ∈ G, (A ∩ B).Nonempty)
    (hA₀ : A₀ ∈ G) (hd : 1 ≤ d) (hDeg : ∀ x ∈ A₀, deg G x ≤ d) :
    G.card ≤ (d - 1) * n + 1 := by
  have hsub : G.erase A₀ ⊆ A₀.biUnion (fun x => (G.filter (x ∈ ·)).erase A₀) := by
    intro B hB
    have hne : B ≠ A₀ := (Finset.mem_erase.mp hB).1
    have hBG : B ∈ G := (Finset.mem_erase.mp hB).2
    obtain ⟨x, hx⟩ := hInt A₀ hA₀ B hBG
    exact Finset.mem_biUnion.mpr ⟨x, (Finset.mem_inter.mp hx).1,
      Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hBG, (Finset.mem_inter.mp hx).2⟩⟩⟩
  have h1 : (G.erase A₀).card ≤ ∑ x ∈ A₀, ((G.filter (x ∈ ·)).erase A₀).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∑ x ∈ A₀, ((G.filter (x ∈ ·)).erase A₀).card ≤ ∑ _x ∈ A₀, (d - 1) := by
    refine Finset.sum_le_sum fun x hx => ?_
    have hmem : A₀ ∈ G.filter (x ∈ ·) := Finset.mem_filter.mpr ⟨hA₀, hx⟩
    have heq : ((G.filter (x ∈ ·)).erase A₀).card + 1 = deg G x :=
      Finset.card_erase_add_one hmem
    have hdx := hDeg x hx
    omega
  have h3 : ∑ _x ∈ A₀, (d - 1) = n * (d - 1) := by
    simp [hUnif A₀ hA₀]
  have h4 : (G.erase A₀).card + 1 = G.card := Finset.card_erase_add_one hA₀
  have hmul : n * (d - 1) = (d - 1) * n := Nat.mul_comm _ _
  omega

private lemma cover_of_deg_le_three {n : ℕ} (hn : 1 ≤ n) (J : Finset (Finset ℕ))
    (hUnif : ∀ A ∈ J, A.card = n)
    (hInt : ∀ A ∈ J, ∀ B ∈ J, (A ∩ B).Nonempty)
    (hDeg3 : ∀ x, deg J x ≤ 3) :
    ∃ T : Finset ℕ, 6 * T.card ≤ 2 * J.card + n + 4 ∧ HitsAll T J := by
  obtain ⟨m, hm⟩ : ∃ m, J.card = m := ⟨J.card, rfl⟩
  induction m using Nat.strong_induction_on generalizing J with
  | _ m ih =>
    by_cases hex3 : ∃ v, 3 ≤ deg J v
    · obtain ⟨v, hv3⟩ := hex3
      have hv_eq : deg J v = 3 := le_antisymm (hDeg3 v) hv3
      have hav_eq : (avoid J v).card + 3 = m := by
        have := deg_add_avoid_card J v; omega
      have hav_deg3 : ∀ x, deg (avoid J v) x ≤ 3 := fun x => by
        refine (Finset.card_le_card ?_).trans (hDeg3 x)
        intro E hE
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hE).1).1,
          (Finset.mem_filter.mp hE).2⟩
      obtain ⟨T', hT'card, hT'hit⟩ := ih (avoid J v).card (by omega) (avoid J v)
        (fun E hE => hUnif E (Finset.mem_filter.mp hE).1)
        (fun E1 hE1 E2 hE2 =>
          hInt E1 (Finset.mem_filter.mp hE1).1 E2 (Finset.mem_filter.mp hE2).1)
        hav_deg3 rfl
      refine ⟨insert v T', ?_, hitsAll_insert_of_avoid hT'hit⟩
      have hins : (insert v T').card ≤ T'.card + 1 := Finset.card_insert_le v T'
      omega
    · push Not at hex3
      have hDeg2 : ∀ x, deg J x ≤ 2 := fun x => Nat.lt_succ_iff.mp (hex3 x)
      rcases Finset.eq_empty_or_nonempty J with rfl | ⟨A₀, hA₀⟩
      · exact ⟨∅, by simp, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
      · have hJcard : J.card ≤ n + 1 := by
          simpa using card_le_of_max_deg_le hUnif hInt hA₀ (by decide : 1 ≤ 2) (fun x _ => hDeg2 x)
        have hNE : ∀ A ∈ J, A.Nonempty := fun A hA => Finset.card_pos.mp (by rw [hUnif A hA]; omega)
        obtain ⟨T, hTcard, hThit⟩ := exists_cover_two_step J hNE hInt
        exact ⟨T, by omega, hThit⟩

private lemma peel_deg_four {n : ℕ} (G : Finset (Finset ℕ))
    (hUnif : ∀ A ∈ G, A.card = n)
    (hInt : ∀ A ∈ G, ∀ B ∈ G, (A ∩ B).Nonempty) :
    ∃ (S : Finset ℕ) (J : Finset (Finset ℕ)),
      (∀ A ∈ J, A.card = n) ∧ (∀ A ∈ J, ∀ B ∈ J, (A ∩ B).Nonempty) ∧
      (∀ x, deg J x ≤ 3) ∧ 4 * S.card + J.card ≤ G.card ∧
      (∀ T, HitsAll T J → HitsAll (S ∪ T) G) := by
  obtain ⟨m, hm⟩ : ∃ m, G.card = m := ⟨G.card, rfl⟩
  induction m using Nat.strong_induction_on generalizing G with
  | _ m ih =>
    by_cases hex4 : ∃ v, 4 ≤ deg G v
    · obtain ⟨v, hv4⟩ := hex4
      have hav_le : (avoid G v).card + 4 ≤ m := by
        have := deg_add_avoid_card G v; omega
      obtain ⟨S', J, hJU, hJI, hJD, hJcard, hJhit⟩ := ih (avoid G v).card (by omega) (avoid G v)
        (fun E hE => hUnif E (Finset.mem_filter.mp hE).1)
        (fun E1 hE1 E2 hE2 =>
          hInt E1 (Finset.mem_filter.mp hE1).1 E2 (Finset.mem_filter.mp hE2).1)
        rfl
      refine ⟨insert v S', J, hJU, hJI, hJD, ?_, ?_⟩
      · have hins : (insert v S').card ≤ S'.card + 1 := Finset.card_insert_le v S'
        omega
      · intro T hT
        rw [Finset.insert_union]
        exact hitsAll_insert_of_avoid (hJhit T hT)
    · push Not at hex4
      exact ⟨∅, G, hUnif, hInt, fun x => Nat.lt_succ_iff.mp (hex4 x), by simp, by simp⟩

private lemma exists_erdosLovaszFamily {n : ℕ} (hn : 1 ≤ n) :
    ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily n F := by
  let U := Finset.range (2 * n - 1)
  refine ⟨U.powersetCard n, ?_, ?_, ?_⟩
  · intro A hA; exact (Finset.mem_powersetCard.mp hA).2
  · intro A hA B hB
    by_contra hEmpty
    have hdisj : Disjoint A B :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hEmpty)
    have hUcard : (A ∪ B).card = 2 * n := by
      rw [Finset.card_union_of_disjoint hdisj, (Finset.mem_powersetCard.mp hA).2,
        (Finset.mem_powersetCard.mp hB).2]; omega
    have hsub : A ∪ B ⊆ U :=
      Finset.union_subset (Finset.mem_powersetCard.mp hA).1 (Finset.mem_powersetCard.mp hB).1
    have hle : (A ∪ B).card ≤ 2 * n - 1 := (Finset.card_le_card hsub).trans (by simp [U])
    omega
  · intro S hScard
    let R := U \ S
    have hUsub : U ⊆ R ∪ S := fun x hx => by
      by_cases hxS : x ∈ S
      · exact Finset.mem_union_right _ hxS
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxS⟩)
    have hUle : U.card ≤ R.card + S.card :=
      (Finset.card_le_card hUsub).trans (Finset.card_union_le R S)
    have hRge : n ≤ R.card := by
      have hUc : U.card = 2 * n - 1 := Finset.card_range _
      omega
    obtain ⟨A, hAR, hAc⟩ := Finset.exists_subset_card_eq hRge
    refine ⟨A, Finset.mem_powersetCard.mpr ⟨hAR.trans Finset.sdiff_subset, hAc⟩, ?_⟩
    exact Finset.disjoint_left.mpr fun x hxS hxA => (Finset.mem_sdiff.mp (hAR hxA)).2 hxS

/-- Erdős and Lovász [ErLo75] proved that $\frac{8}{3}n-3\leq f(n)$ for all $n$. -/
theorem erdos_21.variants.lower (n : ℕ) : (8 / 3 : ℝ) * n - 3 ≤ f n := by
  by_cases hn2 : n < 2
  · have hn01 : n = 0 ∨ n = 1 := by omega
    have hf0 : (0 : ℝ) ≤ (f n : ℝ) := Nat.cast_nonneg _
    rcases hn01 with rfl | rfl <;> norm_num <;> linarith
  · have hn : 2 ≤ n := by omega
    obtain ⟨F₀, hF₀⟩ := exists_erdosLovaszFamily (by omega : 1 ≤ n)
    have hle_f : 8 * n ≤ 3 * f n + 9 := by
      have hbound : ∀ m ∈ {m : ℕ | ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily n F ∧ F.card = m},
          8 * n ≤ 3 * m + 9 := by
        rintro m ⟨F, hF, rfl⟩
        obtain ⟨S, J, hJU, hJI, hJD, hSJcard, hSJhit⟩ := peel_deg_four F hF.1 hF.2.1
        have hJle : J.card ≤ 2 * n + 1 := by
          rcases Finset.eq_empty_or_nonempty J with rfl | ⟨A₀, hA₀⟩
          · simp
          · simpa using card_le_of_max_deg_le hJU hJI hA₀ (by decide : 1 ≤ 3) (fun x _ => hJD x)
        obtain ⟨T, hTcard, hThit⟩ := cover_of_deg_le_three (by omega) J hJU hJI hJD
        have hHitF : HitsAll (S ∪ T) F := hSJhit T hThit
        have hST_ge : n ≤ (S ∪ T).card := by
          by_contra hlt
          obtain ⟨A, hA, hdisj⟩ := hF.2.2 (S ∪ T) (by omega)
          obtain ⟨x, hx⟩ := hHitF A hA
          exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
        have hST_le : (S ∪ T).card ≤ S.card + T.card := Finset.card_union_le S T
        omega
      have hne :
          ({m : ℕ | ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily n F ∧ F.card = m}).Nonempty :=
        ⟨F₀.card, F₀, hF₀, rfl⟩
      exact hbound (f n) (Nat.sInf_mem hne)
    have hcast : (8 : ℝ) * (n : ℝ) ≤ 3 * (f n : ℝ) + 9 := by exact_mod_cast hle_f
    linarith

end Erdos21
