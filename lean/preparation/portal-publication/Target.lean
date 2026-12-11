import Mathlib

open scoped BigOperators

abbrev HexagonPauliPoint := Fin 3 → ZMod 2 × ZMod 2

def hexagonPairing (u v : HexagonPauliPoint) : ZMod 2 :=
  ∑ j, ((u j).1 * (v j).2 + (u j).2 * (v j).1)

noncomputable def hexagonAmbientPoints : Finset HexagonPauliPoint := by
  classical
  exact Finset.univ.filter fun v => v ∈ (⊤ : Submodule (ZMod 2) HexagonPauliPoint) ∧ v ≠ 0

noncomputable def hexagonAmbientLines : Finset (Finset HexagonPauliPoint) := by
  classical
  exact hexagonAmbientPoints.powerset.filter fun l =>
    l.card = 3 ∧ ∀ u ∈ l, ∀ v ∈ l, u ≠ v → u + v ∈ l ∧ hexagonPairing u v = 0

def hexagonPauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def hexagonPauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The canonical single-qubit matrices for the binary labels, with Y = iXZ. -/
noncomputable def hexagonSingleQubit (q : ZMod 2 × ZMod 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if q.1 = 0 then (if q.2 = 0 then 1 else hexagonPauliZ)
  else (if q.2 = 0 then hexagonPauliX else Complex.I • (hexagonPauliX * hexagonPauliZ))

/-- The tensor product of the three single-qubit matrices. -/
noncomputable def hexagonObservable (v : HexagonPauliPoint) :
    Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ :=
  Matrix.of fun x y => ∏ j, hexagonSingleQubit (v j) (x j) (y j)

/-- The sign bit of the Pauli product. On an isotropic line its factors commute. -/
noncomputable def hexagonLineSign (l : Finset HexagonPauliPoint) : ZMod 2 := by
  classical
  exact if (l.toList.map hexagonObservable).prod = -1 then 1 else 0

noncomputable def hexagonViolatedLines (c : Finset (Finset HexagonPauliPoint))
    (f : HexagonPauliPoint → ZMod 2) : Finset (Finset HexagonPauliPoint) := by
  classical
  exact c.filter fun l => (∑ q ∈ l, f q) ≠ hexagonLineSign l

noncomputable def hexagonContextualityDegree (c : Finset (Finset HexagonPauliPoint)) : ℕ :=
  sInf (Set.range fun f : HexagonPauliPoint → ZMod 2 => (hexagonViolatedLines c f).card)

/-- The ambient line condition, degree three, absence of triangles, and planarity. -/
def hexagonClassicalAxioms (h : Finset (Finset HexagonPauliPoint)) : Prop :=
  h ⊆ hexagonAmbientLines ∧
  (∀ q ∈ hexagonAmbientPoints, (h.filter fun l => q ∈ l).card = 3) ∧
  (∀ a b c : HexagonPauliPoint, ∀ l ∈ h, ∀ m ∈ h, ∀ n ∈ h,
    a ≠ b → b ≠ c → c ≠ a → l ≠ m → m ≠ n → n ≠ l →
    a ∈ l → b ∈ l → b ∈ m → c ∈ m → c ∈ n → a ∈ n → False) ∧
  (∀ z a b : HexagonPauliPoint, ∀ l ∈ h, ∀ m ∈ h,
    z ∈ l → z ∈ m → a ∈ l → b ∈ m → hexagonPairing a b = 0)

def wishpool_target_prop : Prop := by
  classical
  let QuadricPoint := {x : Fin 7 → ZMod 2 //
    x ≠ 0 ∧ x 0 * x 3 + x 1 * x 4 + x 2 * x 5 + (x 6)^2 = 0}
  let hexagonLine (x y : QuadricPoint) : Prop :=
    let p (i j : Fin 7) := x.val i * y.val j - x.val j * y.val i
    p 5 1 = p 0 6 ∧ p 0 2 = p 6 1 ∧ p 1 3 = p 2 6 ∧
      p 2 4 = p 6 3 ∧ p 3 5 = p 4 6 ∧ p 4 0 = p 6 5 ∧
      p 0 3 + p 1 4 + p 2 5 = 0
  exact ∀ c : Finset (Finset HexagonPauliPoint),
    c ⊆ hexagonAmbientLines → 0 < hexagonContextualityDegree c →
    ∃ h : Finset (Finset HexagonPauliPoint), hexagonClassicalAxioms h ∧
      (∃ e : QuadricPoint ≃ {q : HexagonPauliPoint // q ∈ hexagonAmbientPoints},
        ∀ x y z : QuadricPoint, x ≠ y → y ≠ z → z ≠ x →
          ((z.val = x.val + y.val ∧ hexagonLine x y) ↔
            ({(e x).val, (e y).val, (e z).val} : Finset HexagonPauliPoint) ∈ h)) ∧
      ∃ f : HexagonPauliPoint → ZMod 2,
        (hexagonViolatedLines c f).card = hexagonContextualityDegree c ∧
        hexagonViolatedLines c f = c ∩ h
