import ErdosProblems.Erdos223.CarrierOdd

/-!
# Mixed neighbourhoods in a dense multipartite graph

Split each designated class into two sets according to adjacency to a test
vertex. Completing edges inside the original classes lets us select triples
in all the sets at once without any original intraclass degree hypothesis.
-/

namespace Erdos223.CarrierOdd

theorem mixed_select {p : ℕ} {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : Fin p → Finset V)
    (hdis : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (B : ℕ) (hB : 1 ≤ B)
    (hbad : ∀ i j, i ≠ j → ∀ x ∈ D i,
      ((D j).filter fun y => ¬ G.Adj x y).card ≤ B)
    (hs : ∀ k, (6 * p) * B + 3 ≤ (D k).card)
    (q : V) (i j : Fin p)
    (hm : ∀ k, k = i ∨ k = j →
      (6 * p) * B + 3 ≤ ((D k).filter fun x => G.Adj q x).card ∧
      (6 * p) * B + 3 ≤ ((D k).filter fun x => ¬ G.Adj q x).card) :
    ∃ T : Fin p → Finset V, (∀ k, 3 ≤ (T k).card) ∧
      (∀ i j, i ≠ j → ∀ x ∈ T i, ∀ y ∈ T j, G.Adj x y) ∧
      (∀ k, k = i ∨ k = j →
        (∃ U ⊆ T k, U.card = 3 ∧ ∀ u ∈ U, G.Adj q u) ∧
        ∃ u ∈ T k, ¬ G.Adj q u) := by
  classical
  let H : SimpleGraph V := {
    Adj := fun x y => x ≠ y ∧ (G.Adj x y ∨ ∃ k, x ∈ D k ∧ y ∈ D k)
    symm := ⟨by
      rintro x y ⟨hne, h⟩
      refine ⟨hne.symm, ?_⟩
      rcases h with h | ⟨k, hx, hy⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨k, hy, hx⟩⟩
    loopless := ⟨fun x h => h.1 rfl⟩ }
  let : DecidableRel H.Adj := Classical.decRel _
  let S : Fin p × Bool → Finset V := fun a =>
    if a.1 = i ∨ a.1 = j then
      if a.2 then (D a.1).filter (fun x => G.Adj q x)
      else (D a.1).filter (fun x => ¬ G.Adj q x)
    else D a.1
  have hsub (a : Fin p × Bool) : S a ⊆ D a.1 := by
    dsimp only [S]
    split
    · split <;> exact Finset.filter_subset _ _
    · exact Finset.Subset.refl _
  have hsize (a : Fin p × Bool) : (6 * p) * B + 3 ≤ (S a).card := by
    dsimp only [S]
    split
    next ha =>
      split
      · exact (hm _ ha).1
      · exact (hm _ ha).2
    · exact hs _
  have hmiss (a b : Fin p × Bool) (x : V) (hx : x ∈ S a) :
      ((S b).filter fun y => ¬ H.Adj x y).card ≤ B := by
    have hxa := hsub a hx
    by_cases hab : a.1 = b.1
    · have hxb : x ∈ D b.1 := hab ▸ hxa
      have hle : ((S b).filter fun y => ¬ H.Adj x y) ⊆ {x} := by
        intro y hy
        obtain ⟨hys, hn⟩ := Finset.mem_filter.mp hy
        rw [Finset.mem_singleton]
        by_contra hne
        exact hn ⟨Ne.symm hne, Or.inr ⟨b.1, hxb, hsub b hys⟩⟩
      exact (Finset.card_le_card hle).trans (by simpa using hB)
    · apply le_trans _ (hbad _ _ hab x hxa)
      apply Finset.card_le_card
      intro y hy
      obtain ⟨hys, hn⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hsub b hys, fun h => hn ⟨h.ne, Or.inl h⟩⟩
  obtain ⟨W, hw, hpairs, _⟩ :=
    exists_complete_on_finset_with_base H S Finset.univ ∅ (6 * p) B 3
      (by simp; omega) (fun a _ => hsize a)
      (fun a _ b _ _ x hx => hmiss a b x hx) (by simp)
  have hw' (a : Fin p × Bool) : W a ⊆ S a ∧ (W a).card = 3 :=
    hw a (Finset.mem_univ _)
  let T := fun k => W (k, true) ∪ W (k, false)
  have hpart {k : Fin p} {x : V} (hx : x ∈ T k) : ∃ b, x ∈ W (k, b) := by
    rcases Finset.mem_union.mp hx with hx | hx
    · exact ⟨true, hx⟩
    · exact ⟨false, hx⟩
  refine ⟨T, ?_, ?_, ?_⟩
  · intro k
    rw [← (hw' (k, true)).2]
    exact Finset.card_le_card Finset.subset_union_left
  · intro a b hab x hx y hy
    obtain ⟨r, hr⟩ := hpart hx
    obtain ⟨s, hs'⟩ := hpart hy
    have hne : (a, r) ≠ (b, s) := fun h => hab (congrArg Prod.fst h)
    have hxy := hpairs (a, r) (Finset.mem_univ _) (b, s) (Finset.mem_univ _)
      hne x hr y hs'
    rcases hxy.2 with h | ⟨k, hxk, hyk⟩
    · exact h
    · have hxa : x ∈ D a := hsub (a, r) ((hw' _).1 hr)
      have hyb : y ∈ D b := hsub (b, s) ((hw' _).1 hs')
      have hak : a = k := by
        by_contra hak
        exact Finset.disjoint_left.mp (hdis a k hak) hxa hxk
      exact (Finset.disjoint_left.mp (hdis a b hab) (hak.symm ▸ hyk) hyb).elim
  · intro k hk
    refine ⟨⟨W (k, true), Finset.subset_union_left, (hw' _).2, ?_⟩, ?_⟩
    · intro u hu
      have h : u ∈ S (k, true) := (hw' _).1 hu
      simp [S, hk] at h
      exact h.2
    · have hne := Finset.card_pos.mp (show 0 < (W (k, false)).card by
        rw [(hw' _).2]; decide)
      obtain ⟨u, hu⟩ := hne
      refine ⟨u, Finset.mem_union_right _ hu, ?_⟩
      have h : u ∈ S (k, false) := (hw' _).1 hu
      simp [S, hk] at h
      exact h.2

end Erdos223.CarrierOdd
