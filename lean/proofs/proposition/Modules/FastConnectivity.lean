import TraceData

open HexCounterexample

instance HexCounterexample.labelledAdjDecidable : DecidableRel labelledGrid.Adj :=
  fun i j => inferInstanceAs (Decidable (j ∈ neighbors i))

def HexCounterexample.afterDeleting (removed : Finset (Fin 30)) :=
  labelledGrid.induce (↑removedᶜ : Set (Fin 30))

def HexCounterexample.traceValid (removed : Finset (Fin 30)) :
    List (Fin 30) → List (Fin 30 × Fin 30) → Bool
  | used, [] => (List.finRange 30).all fun v => decide (v ∈ removed ∨ v ∈ used)
  | used, (parent, child) :: rest =>
    decide (parent ∈ used ∧ child ∉ removed ∧ labelledGrid.Adj parent child) &&
      traceValid removed (child :: used) rest

private theorem trace_sound {removed : Finset (Fin 30)} {root : Fin 30}
    (rootValid : root ∈ removedᶜ) {used : List (Fin 30)} {steps : List (Fin 30 × Fin 30)}
    (connected : ∀ v ∈ used, ∃ hv : v ∈ (↑removedᶜ : Set (Fin 30)),
      (afterDeleting removed).Reachable ⟨root, rootValid⟩ ⟨v, hv⟩)
    (checked : traceValid removed used steps = true) :
    ∀ v ∈ (↑removedᶜ : Set (Fin 30)), ∃ hv : v ∈ (↑removedᶜ : Set (Fin 30)),
      (afterDeleting removed).Reachable ⟨root, rootValid⟩ ⟨v, hv⟩ := by
  induction steps generalizing used with
  | nil =>
    intro v vh
    simp only [traceValid, List.all_eq_true, decide_eq_true_eq] at checked
    have hit := checked v (List.mem_finRange _)
    exact connected v (hit.resolve_left (Finset.mem_compl.mp vh))
  | cons edge rest ih =>
    rcases edge with ⟨u,v⟩
    simp only [traceValid, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨usedU, vKeep, adjacent⟩, checkedTail⟩ := checked
    obtain ⟨hu, reachedU⟩ := connected u usedU
    have keep : v ∈ (↑removedᶜ : Set (Fin 30)) := Finset.mem_compl.mpr vKeep
    have edge : (afterDeleting removed).Adj ⟨u, hu⟩ ⟨v, keep⟩ := adjacent
    apply ih _ checkedTail
    intro w hw
    simp only [List.mem_cons] at hw
    rcases hw with rfl | old
    · exact ⟨keep, reachedU.trans edge.reachable⟩
    · exact connected w old

private theorem connected_of_trace {removed : Finset (Fin 30)} {root : Fin 30}
    (hroot : root ∈ removedᶜ) {steps : List (Fin 30 × Fin 30)}
    (checked : traceValid removed [root] steps = true) : (afterDeleting removed).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨⟨root, hroot⟩, fun v => ?_⟩
  apply (trace_sound hroot ?_ checked v v.property).choose_spec
  intro w hw
  simp only [List.mem_singleton] at hw
  subst w
  exact ⟨hroot, SimpleGraph.Reachable.rfl⟩

def HexCounterexample.triple (x y z : Fin 30) : Finset (Fin 30) := {x,y,z}

private def HexCounterexample.rootFor (i : Fin 30) : Fin 30 :=
  if i = 0 then 1 else 0

private theorem mixed_trace9 :
    ∀ (y : Fin 30), y ≠ 8 → y ≠ 9 → y ≠ 16 →
      let deleted := triple 8 9 y
      rootFor y ∈ deletedᶜ ∧ traceValid deleted [rootFor y] (traces9 y) = true := by
  decide +kernel

private theorem mixed_trace16 :
    ∀ (y : Fin 30), y ≠ 8 → y ≠ 9 → y ≠ 16 →
      let deleted := triple 8 16 y
      rootFor y ∈ deletedᶜ ∧ traceValid deleted [rootFor y] (traces16 y) = true := by
  decide +kernel

theorem HexCounterexample.mixed_connected (x y : Fin 30)
    (first : x = 9 ∨ x = 16) (notMarker : y ≠ 8) (notNine : y ≠ 9) (notSixteen : y ≠ 16) :
    (afterDeleting (triple 8 x y)).Connected := by
  rcases first with rfl | rfl
  · obtain ⟨start, checked⟩ := mixed_trace9 y notMarker notNine notSixteen
    exact connected_of_trace start checked
  · obtain ⟨start, checked⟩ := mixed_trace16 y notMarker notNine notSixteen
    exact connected_of_trace start checked


private theorem disconnected_of_isolated {removed : Finset (Fin 30)} (a b : Fin 30)
    (ha : a ∈ removedᶜ) (hb : b ∈ removedᶜ) (hne : a ≠ b)
    (isolated : ∀ v ∈ removedᶜ, ¬ labelledGrid.Adj a v) :
    ¬ (afterDeleting removed).Connected := by
  intro connected
  have : Nontrivial ↥(↑removedᶜ : Set (Fin 30)) :=
    ⟨⟨⟨a,ha⟩, ⟨b,hb⟩, fun h => hne (congrArg Subtype.val h)⟩⟩
  exact (connected.preconnected.not_isIsolated ⟨a,ha⟩)
    (fun v => isolated v v.property)

theorem HexCounterexample.first_disconnected :
    ¬ (afterDeleting (triple 8 0 1)).Connected := by
  apply disconnected_of_isolated 4 2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem HexCounterexample.second_disconnected :
    ¬ (afterDeleting (triple 8 9 16)).Connected := by
  apply disconnected_of_isolated 12 0
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

noncomputable def HexCounterexample.afterDeletingIso (removed : Finset (Fin 30)) :
    afterDeleting removed ≃g grid.induce (↑(removed.map vertexEquiv.toEmbedding)ᶜ : Set V) where
  toEquiv := Equiv.subtypeEquiv vertexEquiv (by
    intro a
    change a ∈ removedᶜ ↔ vertexEquiv a ∈ (removed.map vertexEquiv.toEmbedding)ᶜ
    simp)
  map_rel_iff' := graphIso.map_rel_iff'
