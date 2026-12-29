import RR.Radii
import RR.Jump
open MeasureTheory Filter RR.Cube RR.Transport RR.Enum
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic (exprAt)
open InvariantsUniversality.JPCube (fairHaar)
open scoped Classical
namespace RR.Laws
noncomputable section

structure Prepared (b : Tape) (valid : ℕ → Prop) (ν : ℕ → Law)
    (a z : Point) (μ : ℕ → Law) : Prop where
  base : Reduces (graph b) (cuts a)
  entries : ∀ i j, (a (rowSlot i j)).val = moments (suite bumps) (μ i) j
  mixture : ∀ i, total Binary.decode (exprAt i) valid a →
    Mixture ν (values Binary.decode (exprAt i) valid a) (μ i)
  above : Reduces (cuts a) (cuts z)
  strict : ¬Reduces (cuts z) (cuts a)
  radii : Reduces (sizeCuts μ z) (cuts z)
  bounds : ∀ n v, 0 < sizes μ z n v ∧ sizes μ z n v ≤ 1 ∧
      ∀ i < n, (μ i : Measure Point).real (ball z (sizes μ z n v)) < budget v

variable {b : Tape} {valid : ℕ → Prop} {ν : ℕ → Law} {a z : Point} {μ : ℕ → Law}

/-- One admissible answer from a binary name has the small ball bound.
The index need not be selected effectively. -/
theorem Prepared.small_answer (p : Prepared b valid ν a z μ) (n v i : ℕ) (l : i < n)
    (t : total Binary.decode (exprAt i) valid a) :
    ∃ r : Tape, Binary.decode r = a ∧ ∃ d, r ∈ answer (exprAt i) valid d ∧
      (ν d : Measure Point).real (ball z (sizes μ z n v)) < budget v := by
  obtain ⟨d,⟨r,h,u⟩,g⟩ := (p.mixture i t).witness _ ((p.bounds n v).2.2 i l)
  exact ⟨r,h,d,u,g⟩

/-- The requested cone base precedes the coding base and all chosen laws.
The higher point and all radius bounds precede sampling the tape. -/
theorem prepare {f : Tape → Tape} (hf : Measurable f) (hi : Invariant f)
    (hs : Cone (fun x => Strict x (f x))) (b : Tape) (valid : ℕ → Prop) (ν : ℕ → Law) :
    ∃ (a z : Point) (μ : ℕ → Law), Prepared b valid ν a z μ ∧
      (∀ r, ActualTuringLe b (name a r) ∧ Strict (name a r) (f (name a r))) ∧
      ∀ᵐ r ∂fairHaar,
        Reduces (graph (f (name a r))) (columns (cuts z) (graph r)) ∧
        Reduces (columns (cuts z) (graph r)) (graph (f (name a r))) ∧
        ∀ s, Reduces (graph s) (columns (cuts z) (graph r)) →
          (∃ m, (r,s) ∉ Universal.joint (cuts a) m) →
          ActualTuringLe s (f (name a r)) ∧ MartinLofRelative (name a r) s := by
  obtain ⟨c,t⟩ := hs
  obtain ⟨u,hb,hc⟩ := tape_cones_meet b c
  obtain ⟨a,μ,h,e,g,w⟩ := law_coding u valid ν (suite bumps)
  have bp : Reduces (graph b) (cuts a) := ((graph_iff _ _).mpr hb).trans h
  have j (r : Tape) := t (name a r) (ActualTuringLe.trans hc (Slice.name_above h r))
  obtain ⟨z,⟨o,s⟩,y⟩ := Slice.continuous_slice a hf hi (Eventually.of_forall j)
  obtain ⟨p,k⟩ := effective_radii o s g
  refine ⟨a,z,μ,⟨bp,e,w,o,s,p,k⟩,fun r => ⟨Slice.name_above bp r,j r⟩,?_⟩
  filter_upwards [y,Universal.extract_if_avoid a] with r v q
  exact ⟨v.1,v.2,fun s l h => ⟨(graph_iff _ _).mp (l.trans v.2),q s h⟩⟩
end
end RR.Laws
