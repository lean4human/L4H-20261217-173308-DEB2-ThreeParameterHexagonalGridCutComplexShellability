import Mathlib

theorem no_shelling_of_split_vertex_link
    {V : Type*} [DecidableEq V] {n : ℕ}
    (facets : Fin n → Finset V) (marker : V) (side : Set V)
    (triangles : ∀ i, (facets i).card = 3)
    (noMixed : ∀ i, marker ∈ facets i → ∀ x ∈ facets i, ∀ y ∈ facets i,
      y ≠ marker → x ∈ side → y ∈ side)
    (leftExists : ∃ i, marker ∈ facets i ∧ ∀ x ∈ facets i, x ∉ side)
    (rightExists : ∃ i, marker ∈ facets i ∧ ∃ x ∈ facets i, x ∈ side)
    (ridge : ∀ ⦃i j⦄, i < j → ∃ l < j, ∃ w ∈ facets j \ facets i,
      facets l ∩ facets j = facets j \ {w}) : False := by
  classical
  let right (i : Fin n) : Prop := ∃ x ∈ facets i, x ∈ side
  have side_iff (i : Fin n) (hi : marker ∈ facets i) {z : V}
      (hz : z ∈ facets i) (zMarker : z ≠ marker) : right i ↔ z ∈ side := by
    constructor
    · rintro ⟨x, hx, inSide⟩
      exact noMixed i hi x hx z hz zMarker inSide
    · exact fun h => ⟨z, hz, h⟩
  have markerOccurs : ∃ m : ℕ, ∃ hm : m < n, marker ∈ facets ⟨m, hm⟩ := by
    obtain ⟨i, hi, _⟩ := leftExists
    exact ⟨i, i.isLt, hi⟩
  obtain ⟨iIn, markerAtI⟩ := Nat.find_spec markerOccurs
  let first : Fin n := ⟨Nat.find markerOccurs, iIn⟩
  have oppositeOccurs : ∃ m : ℕ, ∃ hm : m < n,
      marker ∈ facets ⟨m, hm⟩ ∧ ¬ (right ⟨m, hm⟩ ↔ right first) := by
    by_cases withSide : right first
    · obtain ⟨i, markerAt, without⟩ := leftExists
      exact ⟨i, i.isLt, markerAt, fun eq => by
        obtain ⟨x, hx, inSide⟩ := eq.mpr withSide
        exact without x hx inSide⟩
    · obtain ⟨i, markerAt, existsAt⟩ := rightExists
      exact ⟨i, i.isLt, markerAt, fun eq => withSide (eq.mp existsAt)⟩
  obtain ⟨jIn, markerAtJ, opposite⟩ := Nat.find_spec oppositeOccurs
  let second : Fin n := ⟨Nat.find oppositeOccurs, jIn⟩
  have ordered : first < second := by
    have lower : Nat.find markerOccurs ≤ Nat.find oppositeOccurs :=
      Nat.find_min' markerOccurs ⟨jIn, markerAtJ⟩
    refine lt_of_le_of_ne lower ?_
    intro eq
    exact opposite (by
      change right second ↔ right first
      rw [eq])
  obtain ⟨l, earlier, w, hw, eq⟩ := ridge ordered
  have wMarker : w ≠ marker := fun e =>
    (Finset.mem_sdiff.mp hw).2 (e.symm ▸ markerAtI)
  have hmark : marker ∈ facets l :=
    (Finset.mem_inter.mp (eq.symm ▸ Finset.mem_sdiff.mpr
      ⟨markerAtJ, by simpa using wMarker.symm⟩)).1
  have existsZ : ∃ z ∈ facets second, z ≠ marker ∧ z ≠ w := by
    by_contra! no
    have cover : facets second ⊆ ({marker,w} : Finset V) := by
      intro z hz
      have cases := no z hz
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases same : z = marker
      · exact Or.inl same
      · exact Or.inr (cases same)
    have lower := Finset.card_le_card cover
    have upper : ({marker,w} : Finset V).card ≤ 2 := by
      rw [Finset.card_insert_of_notMem (by simpa using wMarker.symm), Finset.card_singleton]
    rw [triangles] at lower
    omega
  obtain ⟨z, hit, zMarker, zW⟩ := existsZ
  have hz : z ∈ facets l :=
    (Finset.mem_inter.mp (eq.symm ▸ Finset.mem_sdiff.mpr ⟨hit, by simpa using zW⟩)).1
  have sameSide : right l ↔ right second :=
    (side_iff l hmark hz zMarker).trans (side_iff second markerAtJ hit zMarker).symm
  exact Nat.find_min oppositeOccurs earlier
    ⟨l.isLt, hmark, fun same => opposite (sameSide.symm.trans same)⟩
