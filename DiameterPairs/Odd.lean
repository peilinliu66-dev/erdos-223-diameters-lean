import ErdosProblems.Erdos223.CarrierOddExactCore
import DiameterPairs.FiveCover
import DiameterPairs.SevenGeom
import DiameterPairs.StableMin
import DiameterPairs.TripleCover
import DiameterPairs.Weak

/-! # The three eventual upper bounds for odd dimensions d ≥ 5 -/

namespace Erdos223
open Filter CarrierOdd

/-- In five dimensions the two-sphere count includes potentially
nonconcentric configurations. -/
theorem five_upper :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f 5 n ≤ turanNumber 2 n + n := by
  apply eventually_upper_of_stable_min 2 (by decide) (1/100) (by norm_num)
    (fun n => turanNumber 2 n + n) (fun n => Nat.le_add_right _ _) step_five
  filter_upwards [eventually_ge_atTop 300] with n hn
  intro A hA hd P hdeg
  subst n
  apply five_cover hd (by omega) P
  intro v
  have ht : 49 * A.card ≤ 100 * (diameterGraph A).degree v := by
    have := hdeg v
    omega
  have hr : (49 : ℝ) * A.card ≤ 100 * ((diameterGraph A).degree v : ℝ) := by
    exact_mod_cast ht
  linarith

/-- The exceptional three-part case permits three distinct axial heights. -/
theorem seven_upper : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f 7 n ≤ sevenValue n := by
  obtain ⟨ε, he, hc⟩ := stable_triple_cover 3 (by decide)
  apply eventually_upper_of_stable_min 3 (by decide) ε he sevenValue
    turan_le_seven step_seven
  filter_upwards [hc, eventually_ge_atTop 18] with n hcover hn
  intro A hA hd P hdeg
  subst n
  obtain ⟨x, hs, hi, hx, hq⟩ := hcover A rfl P hdeg
  rcases seven_classify x hs hi hx hq hd with hw | hu
  · exact (weak_bound (p := 3) (by decide) A hd hw).trans (seven_weak_le _ hn)
  · exact hu

/-- With at least four parts an exact triple cover forces a weak carrier. -/
theorem high_odd_upper (p : ℕ) (hp : 4 ≤ p) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      f (2*p+1) n ≤ turanNumber p n + ceilQuot n p + (p-1) := by
  obtain ⟨ε, he, hc⟩ := stable_triple_cover p (by omega)
  apply eventually_upper_of_stable_min p (by omega) ε he
    (fun n => turanNumber p n + ceilQuot n p + (p-1))
    (fun _ => by omega) (fun n => step_odd p n (by omega))
  filter_upwards [hc] with n hcover
  intro A hA hd P hdeg
  subst n
  obtain ⟨x, _, hi, hx, hq⟩ := hcover A rfl P hdeg
  choose part hpart using fun q : ↥A => hq q.val q.property
  exact weak_bound (by omega) A hd
    (isWeakCarrierSet_of_exact_cross_unit_triples_four hp part x hi hx hpart)

end Erdos223
