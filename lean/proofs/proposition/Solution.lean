-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Quantum.Contextuality.PerpHyperplaneHexagonContextualityRefutation

open D5.S3.Quantum.Contextuality.LinearDoilyNegativeLineParity
  (canonicalLabel lineProduct lines observable)
open D5.S3.Quantum.Contextuality.PerpHyperplaneHexagonContextualityRefutation
  (IsClassicalHexagon claim contextualityDegree lineSign result violations w)
open D5.S3.Quantum.Information.StabilizerPairLocalUnitaryInequivalence
  (pauliMatrix tensorOp wordOp)

private theorem ambientLines_eq : hexagonAmbientLines = lines w := by
  rfl

private theorem singleQubit_eq (q : ZMod 2 × ZMod 2) :
    hexagonSingleQubit q = pauliMatrix (canonicalLabel q) := by
  by_cases hx : q.1 = 0 <;> by_cases hz : q.2 = 0 <;>
    simp only [hexagonSingleQubit, canonicalLabel, hx, hz, if_true, if_false] <;> rfl

private theorem observable_eq : hexagonObservable = observable (N := 3) := by
  funext v
  simp only [hexagonObservable, observable, wordOp, tensorOp, singleQubit_eq]

private theorem lineSign_eq (l : Finset HexagonPauliPoint) :
    hexagonLineSign l = lineSign l := by
  unfold hexagonLineSign lineSign lineProduct
  rw [observable_eq]

private theorem violationCard_eq (c : Finset (Finset HexagonPauliPoint))
    (f : HexagonPauliPoint → ZMod 2) :
    (hexagonViolatedLines c f).card = violations c f := by
  unfold violations
  congr 1
  ext l
  simp only [hexagonViolatedLines, Finset.mem_filter, lineSign_eq]

private theorem contextualityDegree_eq (c : Finset (Finset HexagonPauliPoint)) :
    hexagonContextualityDegree c = contextualityDegree c := by
  simp only [hexagonContextualityDegree, contextualityDegree, violationCard_eq]

private theorem classicalAxioms_eq (h : Finset (Finset HexagonPauliPoint)) :
    hexagonClassicalAxioms h = IsClassicalHexagon h := by
  rfl

private theorem target_implies_claim (generalized : wishpool_target_prop) : claim := by
  classical
  unfold wishpool_target_prop at generalized
  unfold claim
  intro c hSub hPositive
  have hAmbient : c ⊆ hexagonAmbientLines := by rwa [ambientLines_eq]
  have hContextual : 0 < hexagonContextualityDegree c := by rwa [contextualityDegree_eq]
  obtain ⟨h, hClassical, _hIncidence, f, hOptimal, hExact⟩ :=
    generalized c hAmbient hContextual
  refine ⟨h, ?_, ?_⟩
  · simpa only [classicalAxioms_eq] using hClassical
  · rw [← contextualityDegree_eq, ← hOptimal, hExact]

theorem wishpool_solution : ¬ wishpool_target_prop :=
  fun generalized => result (target_implies_claim generalized)
