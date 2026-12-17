import Target
import FastConnectivity
import LinkObstruction

open HexCounterexample

private def gridFaces : Set (Finset V) :=
  {F | ∃ T : {T : Finset V // T.card = 27 ∧ ¬ (grid.induce (↑T : Set V)).Connected},
    F ⊆ T.valᶜ}

private theorem gridCard : Fintype.card V = 30 := by
  exact (Fintype.card_congr vertexEquiv).symm.trans (Fintype.card_fin _)

private theorem isMaximal_of_disconnected_compl (F : Finset V) (three : F.card = 3)
    (disconnected : ¬ (grid.induce (↑Fᶜ : Set V)).Connected) : Maximal (· ∈ gridFaces) F := by
  constructor
  · have size : Fᶜ.card = 27 := by rw [Finset.card_compl, gridCard, three]
    exact ⟨⟨Fᶜ, size, disconnected⟩, by simp⟩
  · intro P face contains
    obtain ⟨⟨T, size, _⟩, subset⟩ := face
    have bound := Finset.card_le_card subset
    rw [Finset.card_compl, gridCard, size] at bound
    exact (Finset.eq_of_subset_of_card_le contains (three ▸ bound)).ge

private theorem disconnected_compl_of_maximal {F : Finset V} (maximal : Maximal (· ∈ gridFaces) F) :
    ¬ (grid.induce (↑Fᶜ : Set V)).Connected := by
  obtain ⟨⟨T, size, bad⟩, subset⟩ := maximal.1
  have superset : Tᶜ ∈ gridFaces := ⟨⟨T, size, bad⟩, Finset.Subset.rfl⟩
  have eq : F = Tᶜ := Finset.Subset.antisymm subset (maximal.2 superset subset)
  rw [eq, compl_compl]
  exact bad

private noncomputable def marker : V := vertexEquiv 8

private def rightSide : Set V :=
  {v | vertexEquiv.symm v = 9 ∨ vertexEquiv.symm v = 16}

private noncomputable def liftFacet (F : Finset (Fin 30)) : Finset V :=
  F.map vertexEquiv.toEmbedding

private theorem lift_mem (i : Fin 30) (F : Finset (Fin 30)) :
    vertexEquiv i ∈ liftFacet F ↔ i ∈ F := by
  simp [liftFacet]

private theorem lifted_facet {F : Finset (Fin 30)} (three : F.card = 3)
    (bad : ¬ (afterDeleting F).Connected) : Maximal (· ∈ gridFaces) (liftFacet F) := by
  apply isMaximal_of_disconnected_compl _ ((Finset.card_map _).trans three)
  exact fun good => bad ((afterDeletingIso F).connected_iff.mpr good)

private theorem no_mixed_facet {F : Finset V} (maximal : Maximal (· ∈ gridFaces) F)
    (size : F.card = 3) (atMarker : marker ∈ F)
    {x y : V} (hx : x ∈ F) (hy : y ∈ F) (ynotMarker : y ≠ marker) (right : x ∈ rightSide) :
    y ∈ rightSide := by
  by_contra left
  let ix := vertexEquiv.symm x
  let iy := vertexEquiv.symm y
  have which : ix = 9 ∨ ix = 16 := right
  have yEight : iy ≠ 8 := by
    intro eq
    exact ynotMarker (vertexEquiv.symm.injective (by simpa [marker, iy] using eq))
  have yNine : iy ≠ 9 := fun eq => left (Or.inl eq)
  have ySixteen : iy ≠ 16 := fun eq => left (Or.inr eq)
  have ixEight : ix ≠ 8 := by rcases which with h | h <;> simp [h]
  have diff : ix ≠ iy := by
    intro eq
    exact left (by change iy = 9 ∨ iy = 16; rw [← eq]; exact which)
  have hcard : (triple 8 ix iy).card = 3 := by
    have outer : (8 : Fin 30) ∉ ({ix,iy} : Finset (Fin 30)) := by
      simp [ixEight.symm, yEight.symm]
    rw [triple, Finset.card_insert_of_notMem outer,
      Finset.card_insert_of_notMem (by simpa using diff), Finset.card_singleton]
  have subset : liftFacet (triple 8 ix iy) ⊆ F := by
    intro v mem
    rcases Finset.mem_map.mp mem with ⟨i, hi, rfl⟩
    simp only [triple, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact atMarker
    · simpa [ix] using hx
    · simpa [iy] using hy
  have eq : liftFacet (triple 8 ix iy) = F :=
    Finset.eq_of_subset_of_card_le subset (by rw [liftFacet, Finset.card_map, hcard, size])
  have connected := (afterDeletingIso (triple 8 ix iy)).connected_iff.mp
    (mixed_connected ix iy which yEight yNine ySixteen)
  exact disconnected_compl_of_maximal maximal (eq ▸ connected)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro universal
  obtain ⟨n, facets, size, order⟩ := universal 1 3 3 27 (by decide) (by decide) (by decide) (by decide)
  let F := fun i : Fin n => (facets i).val
  have three (i) : (F i).card = 3 := by
    have h := size i
    change (F i).card = Fintype.card V - 27 at h
    rw [gridCard] at h
    exact h
  let first := triple 8 0 1
  let second := triple 8 9 16
  have hFirst : Maximal (· ∈ gridFaces) (liftFacet first) :=
    lifted_facet (by decide +kernel) first_disconnected
  have hSecond : Maximal (· ∈ gridFaces) (liftFacet second) :=
    lifted_facet (by decide +kernel) second_disconnected
  let i := facets.symm ⟨liftFacet first, hFirst⟩
  let j := facets.symm ⟨liftFacet second, hSecond⟩
  have atI : F i = liftFacet first := congrArg Subtype.val (facets.apply_symm_apply _)
  have atJ : F j = liftFacet second := congrArg Subtype.val (facets.apply_symm_apply _)
  apply no_shelling_of_split_vertex_link F marker rightSide three
  · intro m vm x hx y hy notMarker xright
    exact no_mixed_facet (facets m).property (three m) vm hx hy notMarker xright
  · refine ⟨i, ?_, ?_⟩
    · rw [atI, marker, lift_mem]
      decide +kernel
    · intro v hv
      rw [atI] at hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hv
      change ¬ (vertexEquiv.symm (vertexEquiv x) = 9 ∨ vertexEquiv.symm (vertexEquiv x) = 16)
      rw [Equiv.symm_apply_apply]
      have data : ∀ x : Fin 30, x ∈ first → ¬ (x = 9 ∨ x = 16) := by decide +kernel
      exact data _ hx
  · refine ⟨j, ?_, vertexEquiv 9, ?_, ?_⟩
    · rw [atJ, marker, lift_mem]
      decide +kernel
    · rw [atJ, lift_mem]
      decide +kernel
    · simp [rightSide]
  · exact order
