import FirstJump.Theorem
import FirstJump.Prescribed.Literal

/-! The prescribed-generic result for a Borel lift and for its quotient
map. Both the interval dichotomy and A.4.3 are supplied by checked proofs. -/
open MeasureTheory
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.InvariantChoice.FiniteSlices
open FirstJump.Prescribed (StrictInterval DenseOpens OneGeneric Conclusion
  ConstantApprox Coincidence)
open RR (Cone Lift At)

noncomputable section
namespace FirstJump.OrdinaryGenericBridge

theorem interval : Prescribed.BorelInterval := by
  intro f hf hi h
  obtain ⟨H,u⟩ := RR.lift_exists hi
  have a : Cone (At H Interval) := by
    obtain ⟨c,v⟩ := h
    exact ⟨c,fun x l => ⟨f x,u x,v x l⟩⟩
  rcases borel_interval H ⟨f,hf,u⟩ a with ⟨c,v⟩ | ⟨c,v⟩
  · exact Or.inl ⟨c,fun x l => (u x).symm.trans (v x l)⟩
  exact Or.inr ⟨c,fun x l => (u x).symm.trans (v x l)⟩

variable {f : Tape → Tape} {H : ActualDegrees → ActualDegrees}

theorem section_seven (hf : Measurable f) (hi : RR.Invariant f) (h : StrictInterval f) :
    Cone (fun b => ∀ y, actualDegree (f b) = actualDegree y →
      ∀ g, DenseOpens (jumpTape y) g → OneGeneric b g ∧ Conclusion f b y g) :=
  Prescribed.section_seven interval hf hi h

theorem with_random (hf : Measurable f) (hi : RR.Invariant f) (h : StrictInterval f) :
    Cone (fun b => ∀ y, actualDegree (f b) = actualDegree y →
      ∀ g, DenseOpens (jumpTape y) g → OneGeneric b g ∧ Conclusion f b y g ∧
        RR.RandomBelow (join (b,g)) (f (join (b,g)))) := by
  obtain ⟨c,k⟩ := Prescribed.with_random interval RR.borel hf hi h
  refine ⟨c,fun b l y hy g hg => ?_⟩
  have v := k b l y hy g (Prescribed.dense_input hg)
  exact ⟨Prescribed.genuine v.1.1,v⟩

def Computed (b y g r : Tape) :=
  ActualTuringLe r (join (y,g)) ∧
  ActualTotalRecursiveIn (tapeOracle (join (y,g)))
    (fun i => tapeNat ((fun _ : ℕ => r) i.unpair.1) i.unpair.2) ∧
  Set.Finite {e | Coincidence b (fun _ => r) e}

private theorem computed {b y g r : Tape}
    (h : ActualTuringLe r (join (y,g)) ∧ ConstantApprox b (join (y,g)) r) :
    Computed b y g r := by
  obtain ⟨t,A,hA,u,v⟩ := h
  have e : A = fun _ => r := funext hA
  rw [e] at u v
  exact ⟨t,u,v⟩

private theorem strict_lift (u : Lift H f)
    (h : Cone (At H (fun x y => RR.Strict x y ∧ ActualTuringLe y (jumpTape x)))) :
    StrictInterval f := by
  obtain ⟨c,k⟩ := h
  refine ⟨c,fun x t => ?_⟩
  obtain ⟨y,e,⟨l,n⟩,v⟩ := k x t
  obtain ⟨a,b⟩ := (actualDegree_eq_iff _ _).mp (e.symm.trans (u x))
  exact ⟨⟨l.trans a,fun d => n (a.trans d)⟩,b.trans v⟩

/-- The quotient form keeps all representatives at both inputs and
gives one witness along with the assertion for every eligible random. -/
theorem prescribed (lift : ∃ f, Measurable f ∧ Lift H f)
    (strict : Cone (At H (fun x y => RR.Strict x y ∧ ActualTuringLe y (jumpTape x)))) :
    Cone (fun b => ∀ y, H (actualDegree b) = actualDegree y →
      ∀ g, DenseOpens (jumpTape y) g → OneGeneric b g ∧
      ActualTuringLe (jumpTape (join (b,g))) (join (jumpTape b,g)) ∧
      ActualTuringLe (join (jumpTape b,g)) (join (y,g)) ∧
      (∀ v, H (actualDegree (join (b,g))) = actualDegree v →
        ∀ r, MartinLofRelative (join (b,g)) r → ActualTuringLe r v → Computed b y g r) ∧
      ∃ r, MartinLofRelative (join (b,g)) r ∧
        (∀ v, H (actualDegree (join (b,g))) = actualDegree v → ActualTuringLe r v) ∧
        Computed b y g r) := by
  obtain ⟨f,hf,u⟩ := lift
  obtain ⟨c,k⟩ := with_random hf u.invariant (strict_lift u strict)
  refine ⟨c,fun b l y hy g hg => ?_⟩
  obtain ⟨one,⟨_,p,q,all⟩,r,t,m⟩ := k b l y ((u b).symm.trans hy) g hg
  have same (v) (hv : H (actualDegree (join (b,g))) = actualDegree v) :=
    (actualDegree_eq_iff _ _).mp ((u _).symm.trans hv)
  exact ⟨one,p,q,fun v hv z mz tz => computed (all z mz (tz.trans (same v hv).2)),
    r,m,fun v hv => t.trans (same v hv).1,computed (all r m t)⟩

end FirstJump.OrdinaryGenericBridge
