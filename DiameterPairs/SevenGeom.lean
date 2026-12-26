import DiameterPairs.SevenGeomCore
import DiameterPairs.SevenCount

/-! The seven-dimensional upper bound outside weak carriers. -/

namespace Erdos223.CarrierOdd

/-- The two geometric cases for an exact triple cover in dimension seven.
The shifted case is counted here, leaving the common-centre case available
to the weak-carrier argument. -/
theorem seven_classify {A : Finset (Point 7)}
    (x : Fin 3 → Fin 3 → Point 7) (hs : ∀ i a, x i a ∈ A)
    (hi : ∀ i, Function.Injective (x i))
    (hc : ∀ {i j}, i ≠ j → ∀ a b, dist (x i a) (x j b) = 1)
    (cover : ∀ q ∈ A, ∃ i : Fin 3, ∀ j, j ≠ i → ∀ a, dist q (x j a) = 1)
    (hd : IsDiameterOne A) :
    IsWeakCarrierSet (p := 3) A ∨ diameterPairCount A ≤ sevenValue A.card := by
  rcases seven_geometric_cases x hs hi hc cover with
    h | ⟨b, coord, z, r, hz, hr, hm, _, hA, hne⟩
  · exact Or.inl h
  · exact Or.inr (seven_shifted_upper b coord z r hz hr hm hA hne hd)

end Erdos223.CarrierOdd
