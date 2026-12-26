import ErdosProblems.Erdos223.CarrierFiveClassifier
import ErdosProblems.Erdos223.CarrierFiveCoreCompletion
import ErdosProblems.Erdos223.CarrierFiveCross
import Mathlib.Geometry.Euclidean.PerpBisector

/-!
# Reconstructing a five-dimensional carrier from two planar sets

If two large planar sets see one another at unit distance, three neighbours
in either suffice to recover a full carrier membership. The key observation
is that the perpendicular bisector of two possible centres is affine.
-/

namespace Erdos223.FiveCover

open FiveWeakCarrier

noncomputable section

def near (X : Finset (Point 5)) (q : Point 5) : Finset (Point 5) :=
  X.filter fun x => dist q x = 1

@[simp] theorem mem_near {X : Finset (Point 5)} {q x : Point 5} :
    x ∈ near X q ↔ x ∈ X ∧ dist q x = 1 := Finset.mem_filter

theorem near_subset (X : Finset (Point 5)) (q : Point 5) : near X q ⊆ X :=
  Finset.filter_subset _ _

def Planar (X : Finset (Point 5)) : Prop :=
  Module.finrank ℝ (affineSpan ℝ (X : Set (Point 5))).direction ≤ 2

private theorem triple_of_unit {X : Finset (Point 5)}
    (hX : 3 ≤ X.card) (p : Point 5) (hp : ∀ x ∈ X, dist p x = 1) :
    ∃ a : Fin 3 → Point 5, AffineIndependent ℝ a ∧ ∀ i, a i ∈ X := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 3) ≤ Fintype.card X by simpa using hX)
  let a : Fin 3 → Point 5 := fun i => (e i).val
  have ha : ∀ i, a i ∈ X := fun i => (e i).property
  have hcos : EuclideanGeometry.Cospherical (X : Set (Point 5)) :=
    ⟨p, 1, fun x hx => (dist_comm x p).trans (hp x hx)⟩
  refine ⟨a, hcos.affineIndependent ?_ ?_, ha⟩
  · rintro _ ⟨i, rfl⟩
    exact ha i
  · exact fun i j h => e.injective (Subtype.ext h)

/-- Three common neighbours span the entire planar set, which consequently
lies in the perpendicular bisector of the two centres. -/
theorem all_of_three {X : Finset (Point 5)} (hX : Planar X)
    (p : Point 5) (hp : ∀ x ∈ X, dist p x = 1)
    (q : Point 5) (hq : 3 ≤ (near X q).card) :
    ∀ x ∈ X, dist q x = 1 := by
  obtain ⟨a, ha, ham⟩ := triple_of_unit hq q (fun _ h => (mem_near.mp h).2)
  have hsub : Set.range a ⊆ (X : Set (Point 5)) := by
    rintro _ ⟨i, rfl⟩
    exact (mem_near.mp (ham i)).1
  have hspan := affineSpan_mono ℝ hsub
  have hle := AffineSubspace.direction_le hspan
  have hd : Module.finrank ℝ (affineSpan ℝ (Set.range a)).direction = 2 := by
    rw [direction_affineSpan]
    exact ha.finrank_vectorSpan (by norm_num)
  have heq : affineSpan ℝ (Set.range a) = affineSpan ℝ (X : Set (Point 5)) := by
    refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le ?_
      ⟨a 0, mem_affineSpan ℝ (Set.mem_range_self 0)⟩ hspan
    exact Submodule.eq_of_le_of_finrank_eq hle
      (le_antisymm (Submodule.finrank_mono hle) (hX.trans hd.ge))
  have hb : affineSpan ℝ (Set.range a) ≤ AffineSubspace.perpBisector q p := by
    apply affineSpan_le.2
    rintro _ ⟨i, rfl⟩
    obtain ⟨hi, hqi⟩ := mem_near.mp (ham i)
    exact AffineSubspace.mem_perpBisector_iff_dist_eq'.mpr (hqi.trans (hp _ hi).symm)
  rw [heq] at hb
  intro x hx
  exact (AffineSubspace.mem_perpBisector_iff_dist_eq'.mp
    (hb (mem_affineSpan ℝ hx))).trans (hp x hx)

/-- Reconstruct a single carrier that covers all vertices which have at
least three neighbours in either of two planar cross-unit sets. -/
theorem reconstruct {X Y : Finset (Point 5)}
    (hX : 3 ≤ X.card) (hY : 3 ≤ Y.card)
    (hpX : Planar X) (hpY : Planar Y)
    (hxy : ∀ x ∈ X, ∀ y ∈ Y, dist x y = 1) :
    ∃ D : Carrier, ∀ q : Point 5, 3 ≤ (near X q).card ∨ 3 ≤ (near Y q).card →
      q ∈ D.firstSphere ∨ q ∈ D.secondSphere := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < Y.card by omega)
  have hyX : ∀ x ∈ X, dist y x = 1 := fun z hz => (dist_comm y z).trans (hxy z hz y hy)
  obtain ⟨a, ha, ham⟩ := triple_of_unit hX y hyX
  obtain ⟨b, hb, hbm⟩ := triple_of_unit hY x (hxy x hx)
  obtain ⟨D, _, _, hfirst, hsecond⟩ :=
    exists_carrier_of_cross_unit_triples_with_completion a b ha hb
      (fun i j => hxy _ (ham i) _ (hbm j))
  refine ⟨D, fun q h => ?_⟩
  rcases h with h | h
  · exact Or.inr (hsecond q (fun i => all_of_three hpX y hyX q h _ (ham i)))
  · exact Or.inl (hfirst q (fun j => all_of_three hpY x (hxy x hx) q h _ (hbm j)))

end

end Erdos223.FiveCover
