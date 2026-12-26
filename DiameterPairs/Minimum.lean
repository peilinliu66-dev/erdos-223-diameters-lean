import DiameterPairs.Defs
import ErdosProblems.Erdos223.LocalSphere

/-!
# Deleting a vertex of small degree

A violation of the proposed extremal formula either already has the
required minimum degree, or deleting a vertex increases the excess by
at least one. Iteration is bounded by the number of edges at the first
size to which the minimum-degree result applies.
-/

namespace Erdos223
open Filter
open scoped SimpleGraph

/-- A vertex deletion preserves the unit-distance graph on the other
points, even before verifying that the remaining diameter is one. -/
private lemma count_erase_vertex {d : ℕ} (A : Finset (Point d)) (v : ↥A) :
    diameterPairCount (A.erase v.val) =
      diameterPairCount A - (diameterGraph A).degree v := by
  classical
  let e : ↥(A.erase v.val) ≃ {x : ↥A // x ∈ ({v}ᶜ : Set ↥A)} :=
    { toFun := fun x =>
        ⟨⟨x.val, (Finset.mem_erase.mp x.property).2⟩,
          fun h => (Finset.mem_erase.mp x.property).1 (congrArg Subtype.val h)⟩
      invFun := fun x =>
        ⟨x.val.val, Finset.mem_erase.mpr ⟨fun h => x.property (Subtype.ext h), x.val.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let iso : diameterGraph (A.erase v.val) ≃g
      (diameterGraph A).induce ({v}ᶜ : Set ↥A) :=
    { toEquiv := e
      map_rel_iff' := by intro x y; rfl }
  rw [diameterPairCount, iso.card_edgeFinset_eq,
    SimpleGraph.card_edgeFinset_induce_compl_singleton,
    SimpleGraph.card_edgeFinset_deleteIncidenceSet]
  rfl

/-- A bound above the discrete derivative threshold suffices eventually. -/
theorem eventually_upper_of_min {d : ℕ} (hd : 1 ≤ d) (F : ℕ → ℕ)
    (hpos : ∀ᶠ n in atTop, F n > 0)
    (h : ∀ᶠ n in atTop, ∀ A : Finset (Point d), A.card = n → IsDiameterOne A →
      F n < diameterPairCount A →
      (∀ v, F n - F (n-1) ≤ (diameterGraph A).degree v) → False) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f d n ≤ F n := by
  classical
  obtain ⟨N, gate⟩ := eventually_atTop.mp ((h.and hpos).and (eventually_ge_atTop 2))
  have descent (n : ℕ) (hn : N ≤ n) (bad : F (n+1) < f d (n+1)) :
      F n < f d n ∧ f d (n+1) + F n + 1 ≤ f d n + F (n+1) := by
    obtain ⟨⟨clear, _⟩, big⟩ := gate (n+1) (by omega)
    obtain ⟨A, card, diam, edges⟩ := exists_diameterPairCount_eq_f d (n+1) hd big
    have small : ¬ ∀ v, F (n+1) - F n ≤ (diameterGraph A).degree v := by
      intro hall
      apply clear A card diam (edges.symm ▸ bad)
      simpa using hall
    push Not at small
    obtain ⟨v, hv⟩ := small
    have left := count_erase_vertex A v
    have positive := (gate n hn).1.2
    have rem : IsDiameterOne (A.erase v.val) := by
      refine LocalSphere.isDiameterOne_of_diameterPairCount_pos_of_dist_le ?_ (by omega)
      exact fun _ hx _ hy =>
        diam.dist_le (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hy).2
    have le : diameterPairCount (A.erase v.val) ≤ f d n := by
      apply diameterPairCount_le_f _ rem
      rw [Finset.card_erase_of_mem v.property, card, Nat.add_sub_cancel]
    omega
  have budget (n : ℕ) (hn : N ≤ n) (bad : F n < f d n) :
      f d n + n ≤ F n + f d N + N := by
    induction n, hn using Nat.le_induction with
    | base => omega
    | succ n hn ih =>
      obtain ⟨prev, step⟩ := descent n hn bad
      have := ih prev
      omega
  refine ⟨f d N + N, fun n hn => ?_⟩
  by_contra! bad
  have := budget n (by omega) bad
  omega

/-- Discrete derivative bound for the common-axis formula. -/
theorem step_odd (p n : ℕ) (hp : 1 ≤ p) (hn : 2 ≤ n) :
    n ≤ ((turanNumber p n + ceilQuot n p + (p-1)) -
      (turanNumber p (n-1) + ceilQuot (n-1) p + (p-1))) + n / p + 3 := by
  have recu := turanNumber_pred_add_formula hp (show 0 < n by omega)
  have prev : ceilQuot (n-1) p ≤ n / p + 1 := by
    rw [ceilQuot_eq_succ_pred_div (by omega) hp]
    exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) _
  omega

/-- Discrete derivative bound for dimension five. -/
theorem step_five (n : ℕ) (hn : 2 ≤ n) :
    n ≤ ((turanNumber 2 n + n) - (turanNumber 2 (n-1) + (n-1))) + n / 2 + 3 := by
  have recu := turanNumber_pred_add_formula (p := 2) (by decide) (show 0 < n by omega)
  rw [ceilQuot_eq_succ_pred_div (by omega) (by decide)] at recu
  omega

/-- Discrete derivative bound for the corrected dimension-seven formula. -/
theorem step_seven (n : ℕ) (hn : 2 ≤ n) :
    n ≤ (sevenValue n - sevenValue (n-1)) + n / 3 + 3 := by
  unfold sevenValue
  rw [show n-1+1 = n by omega, show (n+1)^2 = n^2 + 2*n + 1 by ring]
  split_ifs <;> omega

end Erdos223
