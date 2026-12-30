import FirstJump.Prescribed.Test
open Set MeasureTheory
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder)
open InvariantsUniversality.Chapter8.MissingMass (join split_join)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Enum
noncomputable section
namespace FirstJump.Prescribed
local notation "R" => ActualTotalRecursiveIn
variable {O : Set (ℕ →. ℕ)} {x y b g r : Tape} {a c : ℕ → ℕ} {P Q : ℕ → Prop}
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

/-- The full interval dichotomy. The strict case follows from this proposition. -/
def BorelInterval : Prop :=
  ∀ f : Tape → Tape, Measurable f → RR.Invariant f →
    RR.Cone (fun x => ActualTuringLe x (f x) ∧ ActualTuringLe (f x) (jumpTape x)) →
    RR.Cone (fun x => actualDegree (f x) = actualDegree x) ∨
    RR.Cone (fun x => actualDegree (f x) = actualDegree (jumpTape x))

def StrictInterval (f : Tape → Tape) :=
  RR.Cone (fun x => RR.Strict x (f x) ∧ ActualTuringLe (f x) (jumpTape x))

def Coincidence (b : Tape) (A : ℕ → Tape) (e : ℕ) :=
  ∃ s, e ≤ s ∧ Matches b (A s) e

def ConstantApprox (b x r : Tape) :=
  ∃ A : ℕ → Tape, (∀ s, A s = r) ∧
    ActualTotalRecursiveIn (tapeOracle x) (fun i => tapeNat (A i.unpair.1) i.unpair.2) ∧
    Set.Finite {e | Coincidence b A e}

theorem constant_approx (l : ActualTuringLe b y) (u : MartinLofRelative y r)
    (v : ActualTuringLe r x) : ConstantApprox b x r := by
  obtain ⟨N,c⟩ := finite_matches l u
  refine ⟨fun _ => r,fun _ => rfl,.comp v .right,?_⟩
  apply (Set.finite_Iio N).subset
  rintro e ⟨s,_,h⟩
  exact lt_of_not_ge fun d => c e d h

def Conclusion (f : Tape → Tape) (b y g : Tape) :=
  Generic b g ∧
  ActualTuringLe (jumpTape (join (b,g))) (join (jumpTape b,g)) ∧
  ActualTuringLe (join (jumpTape b,g)) (join (y,g)) ∧
  ∀ r, MartinLofRelative (join (b,g)) r → ActualTuringLe r (f (join (b,g))) →
    ActualTuringLe r (join (y,g)) ∧ ConstantApprox b (join (y,g)) r

theorem pointwise {f : Tape → Tape}
    (u : ActualTuringLe b y) (v : ActualTuringLe (jumpTape b) y)
    (w : ActualTuringLe (f (join (b,g))) (jumpTape (join (b,g))))
    (p : MeetsDense (jumpTape y) g) : Conclusion f b y g := by
  have d := prescribed_generic u p
  have e := generic_jump d
  have t : ActualTuringLe (join (jumpTape b,g)) (join (y,g)) := join_mono v (ActualTuringLe.refl g)
  refine ⟨d,e,t,fun r ml l => ?_⟩
  have h := ((l.trans w).trans e).trans t
  exact ⟨h,constant_approx (b:=b) (join_projects _ _).1 ml h⟩

theorem jump_cone (iv : BorelInterval) {f : Tape → Tape} (hf : Measurable f)
    (hi : RR.Invariant f) (h : StrictInterval f) :
    RR.Cone (fun x => actualDegree (f x) = actualDegree (jumpTape x)) := by
  obtain ⟨a,v⟩ := h
  rcases iv f hf hi ⟨a,fun x l => ⟨(v x l).1.1,(v x l).2⟩⟩ with ⟨c,t⟩|q
  · have e := t (join (a,c)) (join_projects _ _).2
    exact ((v _ (join_projects a c).1).1.2 ((actualDegree_eq_iff _ _).mp e).1).elim
  exact q

/-- Section 7, for every representative of the output and every prescribed
generic tape, uniformly in the cone base. -/
theorem consequence (iv : BorelInterval) {f : Tape → Tape} (hf : Measurable f)
    (hi : RR.Invariant f) (h : StrictInterval f) :
    RR.Cone (fun b => ∀ y, actualDegree (f b) = actualDegree y →
      ∀ g, MeetsDense (jumpTape y) g → Conclusion f b y g) := by
  obtain ⟨a,u⟩ := jump_cone iv hf hi h
  obtain ⟨c,v⟩ := h
  refine ⟨join (a,c),fun b l y t g p => ?_⟩
  have x : ActualTuringLe a b := (show ActualTuringLe a (join (a,c)) from (join_projects _ _).1).trans l
  have z : ActualTuringLe c b := (show ActualTuringLe c (join (a,c)) from (join_projects _ _).2).trans l
  exact pointwise ((v b z).1.1.trans ((actualDegree_eq_iff _ _).mp t).1)
    (((actualDegree_eq_iff _ _).mp (u b x)).2.trans ((actualDegree_eq_iff _ _).mp t).1)
    (v _ (z.trans (join_projects _ _).1)).2 p

/-- The published relative randomness interface can be plugged in directly. -/
theorem with_random (iv : BorelInterval) (rr : RR.BorelTheorem)
    {f : Tape → Tape} (hf : Measurable f) (hi : RR.Invariant f) (h : StrictInterval f) :
    RR.Cone (fun b => ∀ y, actualDegree (f b) = actualDegree y →
      ∀ g, MeetsDense (jumpTape y) g → Conclusion f b y g ∧
        RR.RandomBelow (join (b,g)) (f (join (b,g)))) := by
  obtain ⟨a,p⟩ := consequence iv hf hi h
  obtain ⟨d,z⟩ := h
  obtain ⟨c,q⟩ := (rr f hf hi ⟨d,fun x u => (z x u).1⟩).1
  refine ⟨join (a,c),fun b l y t g s => ?_⟩
  have x : ActualTuringLe a b := (show ActualTuringLe a (join (a,c)) from (join_projects _ _).1).trans l
  have z : ActualTuringLe c b := (show ActualTuringLe c (join (a,c)) from (join_projects _ _).2).trans l
  exact ⟨p b x y t g s,q _ (z.trans (join_projects _ _).1)⟩

end FirstJump.Prescribed
