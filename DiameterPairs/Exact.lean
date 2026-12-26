import ErdosProblems.Erdos223.Exact
import DiameterPairs.Odd
import DiameterPairs.SevenLower

/-!
# The corrected eventual exact formula

The notation `exactValue` is reserved for the old candidate value. Only
the dimension-seven branch changes. Each threshold is allowed to depend on d.
-/

namespace Erdos223

/-- For d ≥ 4, the exact value for all sufficiently large n. -/
def correctedExactValue (d n : ℕ) : ℕ :=
  if d = 7 then sevenValue n else exactValue d n

theorem five_exact : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f 5 n = turanNumber 2 n + n := by
  obtain ⟨s, hs⟩ := five_upper
  obtain ⟨t, ht⟩ := eventually_exactValue_le_f_five
  refine ⟨max s t, fun n hn => le_antisymm (hs n (by omega)) ?_⟩
  simpa only [exactValue_five] using ht n (by omega)

theorem seven_exact : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f 7 n = sevenValue n := by
  obtain ⟨s, hs⟩ := seven_upper
  exact ⟨max s 18, fun n hn =>
    le_antisymm (hs n (by omega)) (seven_lower_of_eighteen n (by omega))⟩

theorem high_odd_exact (p : ℕ) (hp : 4 ≤ p) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f (2*p+1) n = exactValue (2*p+1) n := by
  obtain ⟨s, hs⟩ := high_odd_upper p hp
  obtain ⟨t, ht⟩ := eventually_exactValue_le_f (2*p+1) (by omega)
  refine ⟨max s t, fun n hn => le_antisymm ?_ (ht n (by omega))⟩
  rw [exactValue_odd (by omega) (by omega) (by omega),
    show (2*p+1) / 2 = p by omega]
  exact hs n (by omega)

/-- The graph-theoretic form of the corrected formula. -/
theorem eventually_corrected (d : ℕ) (hd : 4 ≤ d) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f d n = correctedExactValue d n := by
  by_cases h7 : d = 7
  · subst d
    exact seven_exact
  simp only [correctedExactValue, if_neg h7]
  by_cases h4 : d = 4
  · subst d
    exact eventually_f_eq_exactValue_four
  by_cases h5 : d = 5
  · subst d
    simpa only [exactValue_five] using five_exact
  by_cases h : d % 2 = 0
  · exact eventually_f_eq_exactValue_of_even (by omega) (Nat.even_iff.mpr h)
  have hodd := high_odd_exact (d / 2) (by omega)
  rwa [show 2*(d / 2)+1 = d by omega] at hodd

end Erdos223
