/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

@[expose] public section

open Filter SimpleGraph

namespace Erdos573

open scoped Classical in
/-- $\mathrm{ex}(n;\{C_k : k \in L\})$: the greatest number of edges of a simple graph on `n`
vertices that contains no cycle $C_k$ with $k \in L$ as a (not necessarily induced) subgraph.

`cycleGraph k` is the cycle on `Fin k`. The definition is meaningful only for sets `L` of
lengths `k ≥ 3`, which are the only ones used below: `cycleGraph 0` and `cycleGraph 1` have no
edges, and `cycleGraph 2` is a single edge. -/
noncomputable def cycleExtremalNumber (L : Set ℕ) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun G : SimpleGraph (Fin n) => ∀ k ∈ L, (cycleGraph k).Free G).sup
    fun G => G.edgeFinset.card

open Finset

def IsC4Free {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ u v x y : Fin n, u ≠ v → x ≠ y →
    ¬(G.Adj u x ∧ G.Adj u y ∧ G.Adj v x ∧ G.Adj v y)

theorem isC4Free_of_cycleGraph_four_free {n : ℕ} (G : SimpleGraph (Fin n))
    (hfree : (cycleGraph 4).Free G) : IsC4Free G := by
  intro u v x y huv hxy h
  rcases h with ⟨hux, huy, hvx, hvy⟩
  have hux_ne : u ≠ x := G.ne_of_adj hux
  have huy_ne : u ≠ y := G.ne_of_adj huy
  have hvx_ne : v ≠ x := G.ne_of_adj hvx
  have hvy_ne : v ≠ y := G.ne_of_adj hvy
  let f : Fin 4 → Fin n := fun i =>
    match i with
    | ⟨0, _⟩ => u
    | ⟨1, _⟩ => x
    | ⟨2, _⟩ => v
    | ⟨3, _⟩ => y
  have hf_inj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
    all_goals
      first
      | exact absurd hab hux_ne | exact absurd hab.symm hux_ne
      | exact absurd hab huv | exact absurd hab.symm huv
      | exact absurd hab huy_ne | exact absurd hab.symm huy_ne
      | exact absurd hab hvx_ne | exact absurd hab.symm hvx_ne
      | exact absurd hab hxy | exact absurd hab.symm hxy
      | exact absurd hab hvy_ne | exact absurd hab.symm hvy_ne
  have hf_hom : ∀ {a b : Fin 4}, (cycleGraph 4).Adj a b → G.Adj (f a) (f b) := by
    intro a b hab
    fin_cases a <;> fin_cases b
    all_goals
      first
      | exact absurd hab (by decide)
      | exact hux | exact hux.symm
      | exact huy | exact huy.symm
      | exact hvx | exact hvx.symm
      | exact hvy | exact hvy.symm
  exact hfree ⟨⟨⟨f, hf_hom⟩, hf_inj⟩⟩

def IsC5Free {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ a b c d e : Fin n,
    a ≠ b → a ≠ c → a ≠ d → a ≠ e →
    b ≠ c → b ≠ d → b ≠ e →
    c ≠ d → c ≠ e → d ≠ e →
    ¬(G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a)

theorem isC5Free_of_cycleGraph_five_free {n : ℕ} (G : SimpleGraph (Fin n))
    (hfree : (cycleGraph 5).Free G) : IsC5Free G := by
  intro a b c d e hab hac had hae hbc hbd hbe hcd hce hde h
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  let f : Fin 5 → Fin n := fun i =>
    match i with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => c
    | ⟨3, _⟩ => d
    | ⟨4, _⟩ => e
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    all_goals
      first
      | exact absurd hij hab | exact absurd hij.symm hab
      | exact absurd hij hac | exact absurd hij.symm hac
      | exact absurd hij had | exact absurd hij.symm had
      | exact absurd hij hae | exact absurd hij.symm hae
      | exact absurd hij hbc | exact absurd hij.symm hbc
      | exact absurd hij hbd | exact absurd hij.symm hbd
      | exact absurd hij hbe | exact absurd hij.symm hbe
      | exact absurd hij hcd | exact absurd hij.symm hcd
      | exact absurd hij hce | exact absurd hij.symm hce
      | exact absurd hij hde | exact absurd hij.symm hde
  have hf_hom : ∀ {i j : Fin 5}, (cycleGraph 5).Adj i j → G.Adj (f i) (f j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact absurd hij (by decide)
      | exact h1 | exact h1.symm
      | exact h2 | exact h2.symm
      | exact h3 | exact h3.symm
      | exact h4 | exact h4.symm
      | exact h5 | exact h5.symm
  exact hfree ⟨⟨⟨f, hf_hom⟩, hf_inj⟩⟩

theorem commonNeighbors_card_le_one_of_c4_free {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hfree : (cycleGraph 4).Free G) :
    ∀ x y : Fin n, x ≠ y → ((G.neighborFinset x) ∩ (G.neighborFinset y)).card ≤ 1 := by
  have hc4 : IsC4Free G := isC4Free_of_cycleGraph_four_free G hfree
  intro x y hxy
  by_contra hgt
  have h1lt : 1 < ((G.neighborFinset x) ∩ (G.neighborFinset y)).card := by omega
  rw [Finset.one_lt_card] at h1lt
  rcases h1lt with ⟨u, hu, v, hv, huv⟩
  rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hu hv
  exact hc4 u v x y huv hxy ⟨hu.1.symm, hu.2.symm, hv.1.symm, hv.2.symm⟩

private lemma nat_mul_pred_eq_sq_sub (k : ℕ) : k * (k - 1) = k * k - k := by
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    rw [Nat.mul_succ, Nat.add_sub_cancel]

theorem kst_degree_sq_sum_bound {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hfree : (cycleGraph 4).Free G) :
    ∑ v : Fin n, G.degree v * G.degree v ≤ n * (n - 1) + 2 * G.edgeFinset.card := by
  have hcommon := commonNeighbors_card_le_one_of_c4_free G hfree
  have hlhs : ∑ v : Fin n, G.degree v * (G.degree v - 1) =
      ∑ v : Fin n, ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        if p.1 ∈ G.neighborFinset v ∧ p.2 ∈ G.neighborFinset v then (1 : ℕ) else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_boole, Nat.cast_id]
    have hfilt : (Finset.univ : Finset (Fin n)).offDiag.filter
        (fun p => p.1 ∈ G.neighborFinset v ∧ p.2 ∈ G.neighborFinset v) =
        (G.neighborFinset v).offDiag := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
      tauto
    rw [hfilt, Finset.offDiag_card, ← nat_mul_pred_eq_sq_sub, card_neighborFinset_eq_degree]
  have hord : ∑ v : Fin n, G.degree v * (G.degree v - 1) ≤ n * (n - 1) := by
    rw [hlhs, Finset.sum_comm]
    have hrhs : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
        ∑ v : Fin n, (if p.1 ∈ G.neighborFinset v ∧ p.2 ∈ G.neighborFinset v then (1 : ℕ) else 0)
        ≤ ∑ _p ∈ (Finset.univ : Finset (Fin n)).offDiag, (1 : ℕ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      rw [Finset.mem_offDiag] at hp
      rw [Finset.sum_boole, Nat.cast_id]
      have hfilt : (Finset.univ : Finset (Fin n)).filter
          (fun v => p.1 ∈ G.neighborFinset v ∧ p.2 ∈ G.neighborFinset v) =
          (G.neighborFinset p.1) ∩ (G.neighborFinset p.2) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
          mem_neighborFinset]
        exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
      rw [hfilt]
      exact hcommon p.1 p.2 hp.2.2
    calc
      ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag,
          ∑ v : Fin n, (if p.1 ∈ G.neighborFinset v ∧ p.2 ∈ G.neighborFinset v then (1 : ℕ) else 0)
        ≤ ∑ _p ∈ (Finset.univ : Finset (Fin n)).offDiag, (1 : ℕ) := hrhs
      _ = (Finset.univ : Finset (Fin n)).offDiag.card := by simp
      _ = n * (n - 1) := by
        rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, ← nat_mul_pred_eq_sq_sub]
  have hsplit : ∑ v : Fin n, G.degree v * G.degree v =
      (∑ v : Fin n, G.degree v * (G.degree v - 1)) + ∑ v : Fin n, G.degree v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    cases hd : G.degree v with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring
  rw [hsplit, G.sum_degrees_eq_twice_card_edges]
  exact Nat.add_le_add_right hord _

private lemma rat_cubic_am_gm_core {x y : ℚ} (hx : 0 < x) (hy : 0 < y) :
    3 * x * y ≤ x ^ 2 * y ^ 2 + x + y := by
  set s : ℚ := x + y
  set p : ℚ := x * y
  have hs : 0 < s := add_pos hx hy
  have hp : 0 < p := mul_pos hx hy
  have hgoal_eq : x ^ 2 * y ^ 2 + x + y - 3 * x * y = s - (3 * p - p ^ 2) := by
    dsimp [s, p]; ring
  have hsq : 4 * p ≤ s ^ 2 := by
    have h0 : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
    linarith [show s ^ 2 - 4 * p = (x - y) ^ 2 by dsimp [s, p]; ring]
  by_cases hcase : 3 * p - p ^ 2 ≤ 0
  · linarith
  · have hcase' : 0 < 3 * p - p ^ 2 := lt_of_not_ge hcase
    have hp3 : p < 3 := by
      by_contra hp3_ge
      have hp3' : 3 ≤ p := le_of_not_gt hp3_ge
      have hnonpos : p * (3 - p) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hp) (by linarith)
      linarith [show 3 * p - p ^ 2 = p * (3 - p) by ring]
    have hpoly : (3 * p - p ^ 2) ^ 2 ≤ 4 * p := by
      have hfac : 4 * p - (3 * p - p ^ 2) ^ 2 = p * (p - 1) ^ 2 * (4 - p) := by ring
      have hnonneg : 0 ≤ p * (p - 1) ^ 2 * (4 - p) :=
        mul_nonneg (mul_nonneg (le_of_lt hp) (sq_nonneg (p - 1))) (by linarith)
      linarith
    have hs2 : (3 * p - p ^ 2) ^ 2 ≤ s ^ 2 := le_trans hpoly hsq
    have hle_s : 3 * p - p ^ 2 ≤ s := by
      by_contra hlt
      have hlt' : s < 3 * p - p ^ 2 := lt_of_not_ge hlt
      have hmul1 : s * s < s * (3 * p - p ^ 2) := mul_lt_mul_of_pos_left hlt' hs
      have hmul2 : s * (3 * p - p ^ 2) < (3 * p - p ^ 2) * (3 * p - p ^ 2) :=
        mul_lt_mul_of_pos_right hlt' hcase'
      linarith [show s ^ 2 = s * s by ring,
        show (3 * p - p ^ 2) ^ 2 = (3 * p - p ^ 2) * (3 * p - p ^ 2) by ring]
    linarith

private lemma rat_edge_weight_ineq {du dv t : ℚ}
    (hdu : 0 < du) (hdv : 0 < dv) (ht : 0 < t) :
    3 ≤ du * dv / t ^ 2 + t / du + t / dv := by
  have hx : 0 < du / t := div_pos hdu ht
  have hy : 0 < dv / t := div_pos hdv ht
  have hcore := rat_cubic_am_gm_core hx hy
  have hpos : 0 < (du / t) * (dv / t) := mul_pos hx hy
  have hdiv : 3 ≤ ((du / t) ^ 2 * (dv / t) ^ 2 + du / t + dv / t) / ((du / t) * (dv / t)) := by
    rw [le_div_iff₀ hpos]
    linarith
  have heq : ((du / t) ^ 2 * (dv / t) ^ 2 + du / t + dv / t) / ((du / t) * (dv / t)) =
      du * dv / t ^ 2 + t / du + t / dv := by
    have hdu0 : du ≠ 0 := ne_of_gt hdu
    have hdv0 : dv ≠ 0 := ne_of_gt hdv
    have ht0 : t ≠ 0 := ne_of_gt ht
    field_simp
    ring
  linarith

theorem blakley_roy_degree_prod_bound_nat {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (2 * G.edgeFinset.card) ^ 3 ≤
      n ^ 2 * ∑ u : Fin n, ∑ v ∈ G.neighborFinset u, G.degree u * G.degree v := by
  by_cases hn0 : n = 0
  · subst hn0
    have hempty : G.edgeFinset = ∅ := by
      ext e
      simp only [Finset.notMem_empty, iff_false]
      intro he
      exact Fin.elim0 (Quot.out e).1
    simp [hempty]
  by_cases he0 : G.edgeFinset.card = 0
  · simp [he0]
  have hn_pos : 0 < (n : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have he_pos : 0 < (G.edgeFinset.card : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero he0)
  set S : ℚ := 2 * (G.edgeFinset.card : ℚ)
  have hS_pos : 0 < S := by dsimp [S]; linarith
  set t : ℚ := S / (n : ℚ)
  have ht_pos : 0 < t := div_pos hS_pos hn_pos
  have hS_sum : ∑ u : Fin n, (G.degree u : ℚ) = S := by
    dsimp [S]
    have h := G.sum_degrees_eq_twice_card_edges
    exact_mod_cast h
  have hstep : ∀ u : Fin n, ∀ v ∈ G.neighborFinset u,
      (3 : ℚ) ≤ (G.degree u : ℚ) * (G.degree v : ℚ) / t ^ 2 +
        t / (G.degree u : ℚ) + t / (G.degree v : ℚ) := by
    intro u v hv
    have hadj : G.Adj u v := (G.mem_neighborFinset u v).mp hv
    have hdu : 0 < (G.degree u : ℚ) := by
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v, hv⟩)
    have hdv : 0 < (G.degree v : ℚ) := by
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj.symm⟩)
    exact rat_edge_weight_ineq hdu hdv ht_pos
  have hsum_ineq :
      ∑ u : Fin n, ∑ _v ∈ G.neighborFinset u, (3 : ℚ) ≤
        ∑ u : Fin n, ∑ v ∈ G.neighborFinset u,
          ((G.degree u : ℚ) * (G.degree v : ℚ) / t ^ 2 +
            t / (G.degree u : ℚ) + t / (G.degree v : ℚ)) :=
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v hv => hstep u v hv
  have hlhs3 : ∑ u : Fin n, ∑ _v ∈ G.neighborFinset u, (3 : ℚ) = 3 * S := by
    have h1 : ∀ u : Fin n, ∑ _v ∈ G.neighborFinset u, (3 : ℚ) = 3 * (G.degree u : ℚ) := by
      intro u
      rw [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul, mul_comm]
    simp_rw [h1, ← Finset.mul_sum, hS_sum]
  have hterm_u : ∑ u : Fin n, ∑ _v ∈ G.neighborFinset u, (t / (G.degree u : ℚ)) ≤ S := by
    have hpt : ∀ u : Fin n, ∑ _v ∈ G.neighborFinset u, (t / (G.degree u : ℚ)) ≤ t := by
      intro u
      rw [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
      by_cases hd0 : G.degree u = 0
      · simp [hd0, le_of_lt ht_pos]
      · have hdu_ne : (G.degree u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
        have heq : (G.degree u : ℚ) * (t / (G.degree u : ℚ)) = t := mul_div_cancel₀ t hdu_ne
        linarith
    calc
      ∑ u : Fin n, ∑ _v ∈ G.neighborFinset u, (t / (G.degree u : ℚ))
        ≤ ∑ _u : Fin n, t := Finset.sum_le_sum fun u _ => hpt u
      _ = (n : ℚ) * t := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = S := by dsimp [t]; exact mul_div_cancel₀ S (ne_of_gt hn_pos)
  have hterm_v : ∑ u : Fin n, ∑ v ∈ G.neighborFinset u, (t / (G.degree v : ℚ)) ≤ S := by
    have hswap : ∑ u : Fin n, ∑ v ∈ G.neighborFinset u, (t / (G.degree v : ℚ)) =
        ∑ v : Fin n, ∑ _u ∈ G.neighborFinset v, (t / (G.degree v : ℚ)) := by
      have hrew1 : ∀ u : Fin n, ∑ v ∈ G.neighborFinset u, (t / (G.degree v : ℚ)) =
          ∑ v : Fin n, if G.Adj u v then t / (G.degree v : ℚ) else 0 := by
        intro u
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext v; simp [mem_neighborFinset]
      have hrew2 : ∀ v : Fin n, ∑ _u ∈ G.neighborFinset v, (t / (G.degree v : ℚ)) =
          ∑ u : Fin n, if G.Adj u v then t / (G.degree v : ℚ) else 0 := by
        intro v
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext u; simp [mem_neighborFinset, G.adj_comm]
      simp_rw [hrew1, hrew2]
      exact Finset.sum_comm
    rw [hswap]
    exact hterm_u
  have hsplit_rhs :
      ∑ u : Fin n, ∑ v ∈ G.neighborFinset u,
        ((G.degree u : ℚ) * (G.degree v : ℚ) / t ^ 2 +
          t / (G.degree u : ℚ) + t / (G.degree v : ℚ)) =
      (∑ u : Fin n, ∑ v ∈ G.neighborFinset u, (G.degree u : ℚ) * (G.degree v : ℚ)) / t ^ 2 +
        (∑ u : Fin n, ∑ _v ∈ G.neighborFinset u, (t / (G.degree u : ℚ))) +
        (∑ u : Fin n, ∑ v ∈ G.neighborFinset u, (t / (G.degree v : ℚ))) := by
    simp_rw [Finset.sum_add_distrib]
    congr 1
    congr 1
    simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [hlhs3, hsplit_rhs] at hsum_ineq
  have hmain_div :
      S ≤ (∑ u : Fin n, ∑ v ∈ G.neighborFinset u, (G.degree u : ℚ) * (G.degree v : ℚ)) / t ^ 2 := by
    linarith
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
  have hmul : S * t ^ 2 ≤
      ∑ u : Fin n, ∑ v ∈ G.neighborFinset u, (G.degree u : ℚ) * (G.degree v : ℚ) :=
    (le_div_iff₀ ht2_pos).mp hmain_div
  have hSt2 : (n : ℚ) ^ 2 * (S * t ^ 2) = S ^ 3 := by
    dsimp [t]
    have hn_ne : (n : ℚ) ≠ 0 := ne_of_gt hn_pos
    field_simp
  have hfinal_q : S ^ 3 ≤
      (n : ℚ) ^ 2 * ∑ u : Fin n, ∑ v ∈ G.neighborFinset u, (G.degree u : ℚ) * (G.degree v : ℚ) := by
    have hn2_nonneg : 0 ≤ (n : ℚ) ^ 2 := sq_nonneg (n : ℚ)
    have h1 := mul_le_mul_of_nonneg_left hmul hn2_nonneg
    rw [hSt2] at h1
    exact h1
  have hcast : (((2 * G.edgeFinset.card) ^ 3 : ℕ) : ℚ) ≤
      (((n ^ 2 * ∑ u : Fin n, ∑ v ∈ G.neighborFinset u, G.degree u * G.degree v) : ℕ) : ℚ) := by
    simpa [S] using hfinal_q
  exact_mod_cast hcast

private def Sxy {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x y : Fin n) :
    Finset (Fin n) :=
  {x, y} ∪ G.neighborFinset x ∪ G.neighborFinset y

private def Axy {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x y : Fin n) :
    Finset (Fin n) :=
  G.neighborFinset x \ (insert y (G.neighborFinset y))

private def Nstar {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x y u : Fin n) :
    Finset (Fin n) :=
  G.neighborFinset u \ Sxy G x y

private lemma Sxy_symm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x y : Fin n) :
    Sxy G x y = Sxy G y x := by
  ext w
  simp only [Sxy, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

private lemma Axy_disj_symm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x y : Fin n) :
    Disjoint (Axy G x y) (Axy G y x) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  simp only [Axy, Finset.mem_sdiff, Finset.mem_insert] at hw1 hw2
  exact hw1.2 (Or.inr hw2.1)

private lemma deg_le_card_Nstar_add_two {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hfree4 : (cycleGraph 4).Free G) {x y a : Fin n} (hxy : G.Adj x y) (ha : a ∈ Axy G x y) :
    G.degree a ≤ (Nstar G x y a).card + 2 := by
  have hc4 : IsC4Free G := isC4Free_of_cycleGraph_four_free G hfree4
  have hcommon := commonNeighbors_card_le_one_of_c4_free G hfree4
  simp only [Axy, Finset.mem_sdiff, Finset.mem_insert, mem_neighborFinset, not_or] at ha
  rcases ha with ⟨hxa, hay_ne, hnya⟩
  have hax_ne : a ≠ x := (G.ne_of_adj hxa).symm
  have hsub : G.neighborFinset a ∩ Sxy G x y ⊆
      insert x (G.neighborFinset a ∩ G.neighborFinset x) := by
    intro w hw
    simp only [Sxy, Finset.mem_inter, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, mem_neighborFinset] at hw ⊢
    rcases hw with ⟨haw, ((rfl | rfl) | hxw) | hyw⟩
    · exact Or.inl rfl
    · exact absurd haw.symm hnya
    · exact Or.inr ⟨haw, hxw⟩
    · by_cases hwx : w = x
      · exact Or.inl hwx
      · by_cases hxwa : G.Adj x w
        · exact Or.inr ⟨haw, hxwa⟩
        · exfalso
          exact hc4 x w a y (Ne.symm hwx) hay_ne ⟨hxa, hxy, haw.symm, hyw.symm⟩
  have hcap_le : (G.neighborFinset a ∩ Sxy G x y).card ≤ 2 := by
    calc
      (G.neighborFinset a ∩ Sxy G x y).card
        ≤ (insert x (G.neighborFinset a ∩ G.neighborFinset x)).card := Finset.card_le_card hsub
      _ ≤ (G.neighborFinset a ∩ G.neighborFinset x).card + 1 := Finset.card_insert_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add_right (hcommon a x hax_ne) 1
      _ = 2 := rfl
  have hpart : G.degree a =
      (Nstar G x y a).card + (G.neighborFinset a ∩ Sxy G x y).card := by
    rw [← card_neighborFinset_eq_degree, Nstar]
    exact (Finset.card_sdiff_add_card_inter (G.neighborFinset a) (Sxy G x y)).symm
  omega

private lemma pairwise_disjoint_Nstar_same {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hfree4 : (cycleGraph 4).Free G) {x y a₁ a₂ : Fin n}
    (ha₁ : a₁ ∈ Axy G x y) (ha₂ : a₂ ∈ Axy G x y) (hne : a₁ ≠ a₂) :
    Disjoint (Nstar G x y a₁) (Nstar G x y a₂) := by
  have hc4 : IsC4Free G := isC4Free_of_cycleGraph_four_free G hfree4
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  simp only [Nstar, Sxy, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, mem_neighborFinset] at hw1 hw2
  simp only [Axy, Finset.mem_sdiff, mem_neighborFinset] at ha₁ ha₂
  have hwx : w ≠ x := fun h => hw1.2 (Or.inl (Or.inl (Or.inl h)))
  exact hc4 w x a₁ a₂ hwx hne ⟨hw1.1.symm, hw2.1.symm, ha₁.1, ha₂.1⟩

private lemma disjoint_Nstar_cross {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hfree5 : (cycleGraph 5).Free G) {x y a b : Fin n} (hxy : G.Adj x y)
    (ha : a ∈ Axy G x y) (hb : b ∈ Axy G y x) :
    Disjoint (Nstar G x y a) (Nstar G x y b) := by
  have hc5 : IsC5Free G := isC5Free_of_cycleGraph_five_free G hfree5
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  have hab_ne : a ≠ b := fun hab => Finset.disjoint_left.mp (Axy_disj_symm G x y) ha (hab ▸ hb)
  simp only [Axy, Finset.mem_sdiff, Finset.mem_insert, mem_neighborFinset, not_or] at ha hb
  simp only [Nstar, Sxy, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, mem_neighborFinset] at hw1 hw2
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  have hxa_ne : x ≠ a := G.ne_of_adj ha.1
  have hyb_ne : y ≠ b := G.ne_of_adj hb.1
  have hay_ne : a ≠ y := ha.2.1
  have hbx_ne : b ≠ x := hb.2.1
  have hwx : w ≠ x := fun h => hw1.2 (Or.inl (Or.inl (Or.inl h)))
  have hwy : w ≠ y := fun h => hw1.2 (Or.inl (Or.inl (Or.inr h)))
  have hwa : w ≠ a := fun h => hw1.2 (Or.inl (Or.inr (h ▸ ha.1)))
  have hwb : w ≠ b := fun h => hw1.2 (Or.inr (h ▸ hb.1))
  exact hc5 x a w b y
    hxa_ne hwx.symm hbx_ne.symm hxy_ne
    hwa.symm hab_ne hay_ne
    hwb (hwy)
    hyb_ne.symm
    ⟨ha.1, hw1.1, hw2.1.symm, hb.1.symm, hxy.symm⟩

private lemma edge_neighborhood_deg_sum_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hfree4 : (cycleGraph 4).Free G) (hfree5 : (cycleGraph 5).Free G)
    {x y : Fin n} (hxy : G.Adj x y) :
    (∑ a ∈ Axy G x y, G.degree a) + (∑ b ∈ Axy G y x, G.degree b) ≤
      n + G.degree x + G.degree y := by
  let U := Axy G x y ∪ Axy G y x
  have hpwd : (U : Set (Fin n)).PairwiseDisjoint (Nstar G x y) := by
    intro u hu v hv huv
    simp only [U, Finset.mem_coe, Finset.mem_union] at hu hv
    rcases hu with huA | huB <;> rcases hv with hvA | hvB
    · exact pairwise_disjoint_Nstar_same G hfree4 huA hvA huv
    · exact disjoint_Nstar_cross G hfree5 hxy huA hvB
    · exact (disjoint_Nstar_cross G hfree5 hxy hvA huB).symm
    · change Disjoint (Nstar G x y u) (Nstar G x y v)
      simp only [Nstar, Sxy_symm G x y]
      exact pairwise_disjoint_Nstar_same G hfree4 huB hvB huv
  have hbi_card : (U.biUnion (Nstar G x y)).card = ∑ u ∈ U, (Nstar G x y u).card :=
    Finset.card_biUnion hpwd
  have hdisj_base_bi : Disjoint ({x, y} ∪ U) (U.biUnion (Nstar G x y)) := by
    rw [Finset.disjoint_left]
    intro w hwBase hwBi
    rcases Finset.mem_biUnion.mp hwBi with ⟨u, _, hwN⟩
    have hw_not_S : w ∉ Sxy G x y := (Finset.mem_sdiff.mp hwN).2
    apply hw_not_S
    simp only [U, Sxy, Axy, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton] at hwBase ⊢
    rcases hwBase with hxy_mem | (ha_mem | hb_mem)
    · exact Or.inl (Or.inl hxy_mem)
    · exact Or.inl (Or.inr ha_mem.1)
    · exact Or.inr hb_mem.1
  have hdisj_xy_U : Disjoint ({x, y} : Finset (Fin n)) U := by
    rw [Finset.disjoint_left]
    intro w hwxy hwU
    simp only [U, Axy, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton, mem_neighborFinset] at hwxy hwU
    rcases hwxy with rfl | rfl
    · rcases hwU with h1 | h2
      · exact G.loopless.irrefl w h1.1
      · exact h2.2 (Or.inl rfl)
    · rcases hwU with h1 | h2
      · exact h1.2 (Or.inl rfl)
      · exact G.loopless.irrefl w h2.1
  have hxy_card : ({x, y} : Finset (Fin n)).card = 2 := Finset.card_pair (G.ne_of_adj hxy)
  have hU_card : U.card = (Axy G x y).card + (Axy G y x).card :=
    Finset.card_union_of_disjoint (Axy_disj_symm G x y)
  have hpack : 2 + (Axy G x y).card + (Axy G y x).card + ∑ u ∈ U, (Nstar G x y u).card ≤ n := by
    have hle_univ : (({x, y} ∪ U) ∪ U.biUnion (Nstar G x y)).card ≤ n := by
      calc
        (({x, y} ∪ U) ∪ U.biUnion (Nstar G x y)).card
          ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := by rw [Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_union_of_disjoint hdisj_base_bi,
      Finset.card_union_of_disjoint hdisj_xy_U, hxy_card, hU_card, hbi_card] at hle_univ
    omega
  have hsum_U : ∑ u ∈ U, (Nstar G x y u).card =
      (∑ a ∈ Axy G x y, (Nstar G x y a).card) + (∑ b ∈ Axy G y x, (Nstar G x y b).card) :=
    Finset.sum_union (Axy_disj_symm G x y)
  have hdeg_A : ∑ a ∈ Axy G x y, G.degree a ≤
      (∑ a ∈ Axy G x y, (Nstar G x y a).card) + 2 * (Axy G x y).card := by
    calc
      ∑ a ∈ Axy G x y, G.degree a
        ≤ ∑ a ∈ Axy G x y, ((Nstar G x y a).card + 2) :=
          Finset.sum_le_sum fun a ha => deg_le_card_Nstar_add_two G hfree4 hxy ha
      _ = (∑ a ∈ Axy G x y, (Nstar G x y a).card) + 2 * (Axy G x y).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hdeg_B : ∑ b ∈ Axy G y x, G.degree b ≤
      (∑ b ∈ Axy G y x, (Nstar G x y b).card) + 2 * (Axy G y x).card := by
    calc
      ∑ b ∈ Axy G y x, G.degree b
        ≤ ∑ b ∈ Axy G y x, ((Nstar G y x b).card + 2) :=
          Finset.sum_le_sum fun b hb => deg_le_card_Nstar_add_two G hfree4 hxy.symm hb
      _ = (∑ b ∈ Axy G y x, (Nstar G x y b).card) + 2 * (Axy G y x).card := by
          have heqN : ∀ b ∈ Axy G y x, Nstar G y x b = Nstar G x y b := by
            intro b _; simp only [Nstar, Sxy_symm G x y]
          rw [Finset.sum_add_distrib, Finset.sum_congr rfl fun b hb => by rw [heqN b hb],
            Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard_Ax : (Axy G x y).card ≤ G.degree x := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_le_card Finset.sdiff_subset
  have hcard_Ay : (Axy G y x).card ≤ G.degree y := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_le_card Finset.sdiff_subset
  omega

theorem c4_c5_free_degree_prod_upper {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hfree4 : (cycleGraph 4).Free G) (hfree5 : (cycleGraph 5).Free G) :
    ∑ x : Fin n, ∑ a ∈ G.neighborFinset x, G.degree a * G.degree x ≤
      G.edgeFinset.card * n + 3 * ∑ x : Fin n, G.degree x * G.degree x := by
  have hcommon := commonNeighbors_card_le_one_of_c4_free G hfree4
  let L := ∑ x : Fin n, ∑ y ∈ G.neighborFinset x, ∑ a ∈ Axy G x y, G.degree a
  have hsymm_L : ∑ x : Fin n, ∑ y ∈ G.neighborFinset x, ∑ b ∈ Axy G y x, G.degree b = L := by
    dsimp [L]
    have h1 : ∀ x : Fin n, ∑ y ∈ G.neighborFinset x, (∑ b ∈ Axy G y x, G.degree b) =
        ∑ y : Fin n, if G.Adj x y then ∑ b ∈ Axy G y x, G.degree b else 0 := by
      intro x; rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
      ext y; simp [mem_neighborFinset]
    have h2 : ∀ y : Fin n, ∑ x ∈ G.neighborFinset y, (∑ a ∈ Axy G y x, G.degree a) =
        ∑ x : Fin n, if G.Adj x y then ∑ a ∈ Axy G y x, G.degree a else 0 := by
      intro y; rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
      ext x; simp [mem_neighborFinset, G.adj_comm]
    simp_rw [h1, h2]
    exact Finset.sum_comm
  have hsum_edges :
      2 * L ≤ 2 * (G.edgeFinset.card * n + ∑ x : Fin n, G.degree x * G.degree x) := by
    have hstep := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
      Finset.sum_le_sum fun y (hy : y ∈ G.neighborFinset x) =>
        edge_neighborhood_deg_sum_bound G hfree4 hfree5 ((G.mem_neighborFinset x y).mp hy)
    simp_rw [Finset.sum_add_distrib] at hstep
    rw [hsymm_L] at hstep
    have hconst_n : ∑ x : Fin n, ∑ _y ∈ G.neighborFinset x, n = 2 * (G.edgeFinset.card * n) := by
      have hpt : ∀ x : Fin n, ∑ _y ∈ G.neighborFinset x, n = G.degree x * n := by
        intro x; rw [Finset.sum_const, card_neighborFinset_eq_degree, smul_eq_mul]
      simp_rw [hpt, ← Finset.sum_mul, G.sum_degrees_eq_twice_card_edges, Nat.mul_assoc]
    have hdeg_x : ∑ x : Fin n, ∑ _y ∈ G.neighborFinset x, G.degree x =
        ∑ x : Fin n, G.degree x * G.degree x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_const, card_neighborFinset_eq_degree, smul_eq_mul]
    have hdeg_y : ∑ x : Fin n, ∑ y ∈ G.neighborFinset x, G.degree y =
        ∑ y : Fin n, G.degree y * G.degree y := by
      have h1 : ∀ x : Fin n, ∑ y ∈ G.neighborFinset x, G.degree y =
          ∑ y : Fin n, if G.Adj x y then G.degree y else 0 := by
        intro x; rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
        ext y; simp [mem_neighborFinset]
      have h2 : ∀ y : Fin n, G.degree y * G.degree y =
          ∑ x : Fin n, if G.Adj x y then G.degree y else 0 := by
        intro y
        rw [← Finset.sum_filter]
        have hf : (Finset.univ : Finset (Fin n)).filter (fun x => G.Adj x y) =
            G.neighborFinset y := by
          ext x; simp [mem_neighborFinset, G.adj_comm]
        rw [hf, Finset.sum_const, card_neighborFinset_eq_degree, smul_eq_mul]
      simp_rw [h1, h2]
      exact Finset.sum_comm
    rw [hconst_n, hdeg_x, hdeg_y] at hstep
    omega
  have hL_le : L ≤ G.edgeFinset.card * n + ∑ x : Fin n, G.degree x * G.degree x := by omega
  have hL_ge : ∑ x : Fin n, ∑ a ∈ G.neighborFinset x, G.degree a * G.degree x ≤
      L + 2 * ∑ x : Fin n, G.degree x * G.degree x := by
    have hper_x : ∀ x : Fin n,
        ∑ a ∈ G.neighborFinset x, G.degree a * G.degree x ≤
          (∑ y ∈ G.neighborFinset x, ∑ a ∈ Axy G x y, G.degree a) +
            2 * ∑ a ∈ G.neighborFinset x, G.degree a := by
      intro x
      have hswap_inner : ∑ y ∈ G.neighborFinset x, ∑ a ∈ Axy G x y, G.degree a =
          ∑ a ∈ G.neighborFinset x,
            ((G.neighborFinset x).filter (fun y => a ∈ Axy G x y)).card * G.degree a := by
        have h1 : ∀ y ∈ G.neighborFinset x, ∑ a ∈ Axy G x y, G.degree a =
            ∑ a ∈ G.neighborFinset x, if a ∈ Axy G x y then G.degree a else 0 := by
          intro y _
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext a
          simp only [Axy, Finset.mem_sdiff, Finset.mem_filter]
          tauto
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      rw [hswap_inner, mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a ha => ?_
      have hxa : G.Adj x a := (G.mem_neighborFinset x a).mp ha
      have hbad_sub : (G.neighborFinset x).filter (fun y => ¬(a ∈ Axy G x y)) ⊆
          insert a (G.neighborFinset x ∩ G.neighborFinset a) := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_inter, Axy, Finset.mem_sdiff, Finset.mem_insert,
          mem_neighborFinset, not_and, not_not] at hy ⊢
        have hcond := hy.2 hxa
        rcases hcond with rfl | hya
        · exact Or.inl rfl
        · exact Or.inr ⟨hy.1, hya.symm⟩
      have hbad_le2 : ((G.neighborFinset x).filter (fun y => ¬(a ∈ Axy G x y))).card ≤ 2 := by
        calc
          ((G.neighborFinset x).filter (fun y => ¬(a ∈ Axy G x y))).card
            ≤ (insert a (G.neighborFinset x ∩ G.neighborFinset a)).card :=
              Finset.card_le_card hbad_sub
          _ ≤ (G.neighborFinset x ∩ G.neighborFinset a).card + 1 := Finset.card_insert_le _ _
          _ ≤ 1 + 1 := Nat.add_le_add_right (hcommon x a (G.ne_of_adj hxa)) 1
          _ = 2 := rfl
      have hgood_add_bad :
          ((G.neighborFinset x).filter (fun y => a ∈ Axy G x y)).card +
            ((G.neighborFinset x).filter (fun y => ¬(a ∈ Axy G x y))).card = G.degree x := by
        have hdisj_f : Disjoint
            ((G.neighborFinset x).filter (fun y => a ∈ Axy G x y))
            ((G.neighborFinset x).filter (fun y => ¬(a ∈ Axy G x y))) := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          exact (Finset.mem_filter.mp hy2).2 (Finset.mem_filter.mp hy1).2
        have hunion_f :
            ((G.neighborFinset x).filter (fun y => a ∈ Axy G x y)) ∪
              ((G.neighborFinset x).filter (fun y => ¬(a ∈ Axy G x y))) = G.neighborFinset x := by
          ext y
          simp only [Finset.mem_union, Finset.mem_filter]
          by_cases h : a ∈ Axy G x y <;> simp [h]
        rw [← Finset.card_union_of_disjoint hdisj_f, hunion_f, card_neighborFinset_eq_degree]
      have hdx_le : G.degree x ≤
          ((G.neighborFinset x).filter (fun y => a ∈ Axy G x y)).card + 2 := by omega
      calc
        G.degree a * G.degree x
          ≤ G.degree a * (((G.neighborFinset x).filter (fun y => a ∈ Axy G x y)).card + 2) :=
            Nat.mul_le_mul_left _ hdx_le
        _ = ((G.neighborFinset x).filter (fun y => a ∈ Axy G x y)).card * G.degree a +
              2 * G.degree a := by ring
    have hsum_x := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hper_x x
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_x
    have hsum_da : ∑ x : Fin n, ∑ a ∈ G.neighborFinset x, G.degree a =
        ∑ a : Fin n, G.degree a * G.degree a := by
      have h1 : ∀ x : Fin n, ∑ a ∈ G.neighborFinset x, G.degree a =
          ∑ a : Fin n, if G.Adj x a then G.degree a else 0 := by
        intro x; rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
        ext a; simp [mem_neighborFinset]
      have h2 : ∀ a : Fin n, G.degree a * G.degree a =
          ∑ x : Fin n, if G.Adj x a then G.degree a else 0 := by
        intro a
        rw [← Finset.sum_filter]
        have hf : (Finset.univ : Finset (Fin n)).filter (fun x => G.Adj x a) =
            G.neighborFinset a := by
          ext x; simp [mem_neighborFinset, G.adj_comm]
        rw [hf, Finset.sum_const, card_neighborFinset_eq_degree, smul_eq_mul]
      simp_rw [h1, h2]
      exact Finset.sum_comm
    rw [hsum_da] at hsum_x
    exact hsum_x
  omega

theorem cycleExtremalNumber_c4_c5_cubic_bound (n : ℕ) :
    8 * (cycleExtremalNumber {4, 5} n) ^ 3 ≤
      n ^ 2 * (cycleExtremalNumber {4, 5} n * n +
        3 * (n * (n - 1) + 2 * cycleExtremalNumber {4, 5} n)) := by
  classical
  let S := Finset.univ.filter fun G : SimpleGraph (Fin n) =>
    ∀ k ∈ ({4, 5} : Set ℕ), (cycleGraph k).Free G
  by_cases hne : S.Nonempty
  · obtain ⟨G, hG, hsup⟩ := Finset.exists_mem_eq_sup S hne (fun G => G.edgeFinset.card)
    change cycleExtremalNumber {4, 5} n = G.edgeFinset.card at hsup
    rw [hsup]
    have hmem := (Finset.mem_filter.mp hG).2
    have hfree4 : (cycleGraph 4).Free G := hmem 4 (by simp)
    have hfree5 : (cycleGraph 5).Free G := hmem 5 (by simp)
    have hbr := blakley_roy_degree_prod_bound_nat G
    have hsym_prod : ∑ u : Fin n, ∑ v ∈ G.neighborFinset u, G.degree u * G.degree v =
        ∑ u : Fin n, ∑ v ∈ G.neighborFinset u, G.degree v * G.degree u := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => mul_comm _ _
    rw [hsym_prod] at hbr
    have hup := c4_c5_free_degree_prod_upper G hfree4 hfree5
    have hkst := kst_degree_sq_sum_bound G hfree4
    have h8 : 8 * G.edgeFinset.card ^ 3 = (2 * G.edgeFinset.card) ^ 3 := by ring
    rw [h8]
    calc
      (2 * G.edgeFinset.card) ^ 3
        ≤ n ^ 2 * ∑ u : Fin n, ∑ v ∈ G.neighborFinset u, G.degree v * G.degree u := hbr
      _ ≤ n ^ 2 * (G.edgeFinset.card * n + 3 * ∑ x : Fin n, G.degree x * G.degree x) :=
          Nat.mul_le_mul_left _ hup
      _ ≤ n ^ 2 * (G.edgeFinset.card * n + 3 * (n * (n - 1) + 2 * G.edgeFinset.card)) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hkst) _)
  · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hzero : cycleExtremalNumber {4, 5} n = 0 := by
      change S.sup (fun G : SimpleGraph (Fin n) => G.edgeFinset.card) = 0
      rw [hempty, Finset.sup_empty, bot_eq_zero]
    rw [hzero]
    simp

theorem erdos_573_c4_c5_real_all_n (n : ℕ) :
    (cycleExtremalNumber {4, 5} n : ℝ) ≤ ((n : ℝ) / 2) ^ (3 / 2 : ℝ) + 2 * (n : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hz : cycleExtremalNumber {4, 5} 0 = 0 := by
      have hc0 : 8 * (cycleExtremalNumber {4, 5} 0) ^ 3 ≤ 0 := by
        simpa using cycleExtremalNumber_c4_c5_cubic_bound 0
      rcases Nat.eq_zero_or_pos (cycleExtremalNumber {4, 5} 0) with h0 | hpos
      · exact h0
      · exfalso
        have hpow : 1 ≤ (cycleExtremalNumber {4, 5} 0) ^ 3 := Nat.one_le_pow 3 _ hpos
        omega
    have hr0 : (0 : ℝ) ≤ ((0 : ℝ) / 2) ^ (3 / 2 : ℝ) :=
      Real.rpow_nonneg (by norm_num) _
    simp only [Nat.cast_zero, hz, mul_zero, add_zero]
    exact hr0
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hcub_nat := cycleExtremalNumber_c4_c5_cubic_bound n
  have hsq_le : n * (n - 1) ≤ n ^ 2 := by
    calc n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      _ = n ^ 2 := (sq n).symm
  have hcub_weak_nat :
      8 * (cycleExtremalNumber {4, 5} n) ^ 3 ≤
        n ^ 2 * (cycleExtremalNumber {4, 5} n * n +
          3 * (n ^ 2 + 2 * cycleExtremalNumber {4, 5} n)) :=
    le_trans hcub_nat (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left 3
      (Nat.add_le_add_right hsq_le _)) _))
  set e : ℝ := (cycleExtremalNumber {4, 5} n : ℝ)
  set M : ℝ := ((n : ℝ) / 2) ^ (3 / 2 : ℝ)
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) / 2 := div_nonneg (Nat.cast_nonneg n) (by norm_num)
  have hM0 : 0 ≤ M := Real.rpow_nonneg hn_nonneg _
  have hM2 : 8 * M ^ 2 = (n : ℝ) ^ 3 := by
    have h32 : (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    have hpow : M ^ (2 : ℕ) = ((n : ℝ) / 2) ^ (3 : ℕ) := by
      dsimp [M]
      rw [← Real.rpow_natCast (((n : ℝ) / 2) ^ (3 / 2 : ℝ)) 2,
        ← Real.rpow_mul hn_nonneg, h32, Real.rpow_natCast]
    rw [hpow]
    ring
  have hM3 : 8 * M ^ 3 = M * (n : ℝ) ^ 3 := by
    calc 8 * M ^ 3 = (8 * M ^ 2) * M := by ring
      _ = (n : ℝ) ^ 3 * M := by rw [hM2]
      _ = M * (n : ℝ) ^ 3 := by ring
  have hcub_r : 8 * e ^ 3 ≤ (n : ℝ) ^ 2 * (e * (n : ℝ) + 3 * ((n : ℝ) ^ 2 + 2 * e)) := by
    have hq : (((8 * (cycleExtremalNumber {4, 5} n) ^ 3) : ℕ) : ℝ) ≤
        (((n ^ 2 * (cycleExtremalNumber {4, 5} n * n +
          3 * (n ^ 2 + 2 * cycleExtremalNumber {4, 5} n))) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hcub_weak_nat
    dsimp [e]
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using hq
  by_contra hnot_le
  have hgt : M + 2 * (n : ℝ) < e := lt_of_not_ge hnot_le
  set d : ℝ := e - (M + 2 * (n : ℝ))
  have hd : 0 < d := sub_pos.mpr hgt
  have hexp :
      8 * e ^ 3 - (n : ℝ) ^ 2 * (e * (n : ℝ) + 3 * ((n : ℝ) ^ 2 + 2 * e)) =
        (8 * M ^ 3 - M * (n : ℝ) ^ 3) +
        3 * (8 * M ^ 2 - (n : ℝ) ^ 3) * (2 * (n : ℝ) + d) +
        (n : ℝ) ^ 4 + 90 * M * (n : ℝ) ^ 2 + 52 * (n : ℝ) ^ 3 +
        d * (2 * (n : ℝ) ^ 3 + 24 * M * (4 * (n : ℝ) + d) + 90 * (n : ℝ) ^ 2 +
          48 * (n : ℝ) * d + 8 * d ^ 2) := by
    dsimp [d]
    ring
  rw [hM3, hM2] at hexp
  have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hpos_n4 : 0 < (n : ℝ) ^ 4 := pow_pos (by linarith) 4
  have hnonneg_M_n2 : 0 ≤ M * (n : ℝ) ^ 2 := mul_nonneg hM0 (sq_nonneg _)
  have hnonneg_n3 : 0 ≤ (n : ℝ) ^ 3 := pow_nonneg (by linarith) 3
  have hnonneg_d_tail :
      0 ≤ d * (2 * (n : ℝ) ^ 3 + 24 * M * (4 * (n : ℝ) + d) + 90 * (n : ℝ) ^ 2 +
        48 * (n : ℝ) * d + 8 * d ^ 2) := by
    apply mul_nonneg (le_of_lt hd)
    have t0 : 0 ≤ 2 * (n : ℝ) ^ 3 := mul_nonneg (by norm_num) hnonneg_n3
    have t1 : 0 ≤ 24 * M * (4 * (n : ℝ) + d) :=
      mul_nonneg (mul_nonneg (by norm_num) hM0) (by linarith)
    have t2 : 0 ≤ 90 * (n : ℝ) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    have t3 : 0 ≤ 48 * (n : ℝ) * d :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (le_of_lt hd)
    have t4 : 0 ≤ 8 * d ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
    linarith
  linarith

/--
Erdős and Simonovits [ErSi82] proved that
$$\mathrm{ex}(n;\{C_4,C_5\})=(n/2)^{3/2}+O(n).$$

The source writes an equality; only the upper bound is stated here.
-/
theorem erdos_573.variants.c4_c5 :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      (cycleExtremalNumber {4, 5} n : ℝ) ≤ ((n : ℝ) / 2) ^ (3 / 2 : ℝ) + C * n :=
  ⟨2, Filter.Eventually.of_forall erdos_573_c4_c5_real_all_n⟩

end Erdos573
