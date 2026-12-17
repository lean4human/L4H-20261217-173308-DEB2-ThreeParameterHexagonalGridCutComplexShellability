import Target
import Mathlib

abbrev HexCounterexample.V := ↥(chandrakarGridVertices 1 3 3)

def HexCounterexample.grid : SimpleGraph HexCounterexample.V :=
  chandrakarThreeParameterHexagonalGrid 1 3 3

def HexCounterexample.coordinates : Fin 30 → ℤ × ℤ := ![(-2, 0), (-2, 2), (-2, 4), (-1, -1), (-1, 1), (-1, 3), (-1, 5), (1, -1), (1, 1), (1, 3), (1, 5), (2, 0), (2, 2), (2, 4), (2, 6), (4, 0), (4, 2), (4, 4), (4, 6), (5, 1), (5, 3), (5, 5), (5, 7), (7, 1), (7, 3), (7, 5), (7, 7), (8, 2), (8, 4), (8, 6)]

def HexCounterexample.neighbors : Fin 30 → List (Fin 30) := ![
  [3, 4],
  [4, 5],
  [5, 6],
  [0, 7],
  [0, 1, 8],
  [1, 2, 9],
  [2, 10],
  [3, 11],
  [4, 11, 12],
  [5, 12, 13],
  [6, 13, 14],
  [7, 8, 15],
  [8, 9, 16],
  [9, 10, 17],
  [10, 18],
  [11, 19],
  [12, 19, 20],
  [13, 20, 21],
  [14, 21, 22],
  [15, 16, 23],
  [16, 17, 24],
  [17, 18, 25],
  [18, 26],
  [19, 27],
  [20, 27, 28],
  [21, 28, 29],
  [22, 29],
  [23, 24],
  [24, 25],
  [25, 26]]

private theorem all_indices_are_vertices :
    ∀ i : Fin 30, HexCounterexample.coordinates i ∈ chandrakarGridVertices 1 3 3 := by
  decide +kernel

def HexCounterexample.vertex (i : Fin 30) : HexCounterexample.V :=
  ⟨HexCounterexample.coordinates i, all_indices_are_vertices i⟩

private theorem coordinates_injective : Function.Injective HexCounterexample.coordinates := by
  decide +kernel

private theorem vertex_card : Fintype.card HexCounterexample.V = 30 := by
  decide +kernel

noncomputable def HexCounterexample.vertexEquiv : Fin 30 ≃ HexCounterexample.V :=
  Equiv.ofBijective HexCounterexample.vertex
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun _ _ h => coordinates_injective (congrArg Subtype.val h), by rw [Fintype.card_fin, vertex_card]⟩)

instance HexCounterexample.gridAdjDecidable : DecidableRel HexCounterexample.grid.Adj := by
  intro x y
  unfold HexCounterexample.grid chandrakarThreeParameterHexagonalGrid
  dsimp
  infer_instance

theorem HexCounterexample.adj_table :
    ∀ i j, HexCounterexample.grid.Adj (HexCounterexample.vertex i) (HexCounterexample.vertex j)
      ↔ j ∈ HexCounterexample.neighbors i := by
  decide +kernel

def HexCounterexample.labelledGrid : SimpleGraph (Fin 30) where
  Adj i j := j ∈ HexCounterexample.neighbors i
  symm := ⟨by
    change ∀ i j : Fin 30, j ∈ HexCounterexample.neighbors i → i ∈ HexCounterexample.neighbors j
    decide +kernel⟩
  loopless := ⟨by
    change ∀ i : Fin 30, i ∉ HexCounterexample.neighbors i
    decide +kernel⟩

noncomputable def HexCounterexample.graphIso : HexCounterexample.labelledGrid ≃g HexCounterexample.grid where
  toEquiv := HexCounterexample.vertexEquiv
  map_rel_iff' := HexCounterexample.adj_table _ _
