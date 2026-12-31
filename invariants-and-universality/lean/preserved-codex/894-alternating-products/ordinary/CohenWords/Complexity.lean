import CohenWords.Cylinder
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
open Filter
noncomputable section
namespace CohenWords
local notation "R" => ActualTotalRecursiveIn
local notation "D" => ActualDegrees
local notation "δ" => actualDegree
local infixl:65 " ⊔ₜ " => fun x y => join (x,y)
local infix:50 " ≤ₜ " => ActualTuringLe
set_option maxHeartbeats 2500000
set_option maxRecDepth 4400
variable {A B G Z V S W T X Y : Tape}

open FirstJump.Prescribed (Fits fits_self cover fits_mask tape_eq)
variable {P Q : Tape → ℕ → Prop} {f g : ℕ → ℕ} {U : Tape → ℕ → ℕ → Prop}

def SigmaTwo (B : Tape) (P : Tape → ℕ → Prop) :=
  ∃ H, Opens B H ∧ ∀ r i, P r i ↔ ∃ j, ¬ H r (Nat.pair i j)
def PiThree (B : Tape) (E : Set Tape) :=
  ∃ H, Opens B H ∧ ∀ r, r ∈ E ↔ ∀ i, ∃ j, ¬ H r (Nat.pair i j)
def WeakThree (B r : Tape) :=
  ∀ E : Set Tape, PiThree B E → fairHaar E = 0 → r ∉ E

theorem op_conflict (B : Tape) : Opens B (fun r w => ¬ Fits r w) := by
  let E (i : ℕ) := i.unpair.1.unpair.1 ≤ i.unpair.2.unpair.1 ∧
    ¬ Fits i.unpair.2.unpair.2.testBit i.unpair.1
  have t : Check (tapeOracle B) E :=
    (Check.le (projL .left) (projL .right)).and (fits_mask (projR .right) .left).not
  refine ⟨E,semi_check t,fun r w => ?_⟩
  simp only [E,Nat.unpair_pair]
  constructor
  · intro e
    obtain ⟨u,g,f⟩ := cover r w.unpair.1
    exact ⟨u,f,g.ge,fun h => e (fits_of f ⟨g.ge,h⟩)⟩
  rintro ⟨u,g,h,k⟩ f
  exact k (refines_of g f h).2

theorem Opens.sigma (h : Opens B P) : SigmaTwo B P := by
  obtain ⟨E,⟨T,d,e⟩,p⟩ := h
  have u := d.not.reindex (.pair (.pair .left (projL .right)) (projR .right))
  have f := ((op_conflict B).sub (projL .right)).or (op_check u)
  refine ⟨_,f,fun r i => ?_⟩
  simp only [Nat.unpair_pair,p,e,not_or,not_not]
  exact ⟨fun ⟨w,a,k,b⟩ => ⟨Nat.pair w k,by simpa using And.intro a b⟩,
    fun ⟨_,a,b⟩ => ⟨_,a,_,b⟩⟩

theorem sigma_not (h : Opens B (fun r k => U r k.unpair.1 k.unpair.2)) :
    SigmaTwo B (fun r i => ∃ j, ¬ U r i j) :=
  ⟨_,h,fun r i => by simp only [Nat.unpair_pair]⟩

theorem SigmaTwo.or (h : SigmaTwo B P) (t : SigmaTwo B Q) :
    SigmaTwo B (fun r i => P r i ∨ Q r i) := by
  obtain ⟨_,p,a⟩ := h
  obtain ⟨_,q,b⟩ := t
  refine ⟨_,p.and q,fun r i => ?_⟩
  simp only [a,b,← exists_or,not_and_or]

theorem SigmaTwo.all (h : SigmaTwo B P) : PiThree B {r | ∀ i, P r i} := by
  obtain ⟨_,t,e⟩ := h
  exact ⟨_,t,fun r => forall_congr' (e r)⟩

theorem PiThree.inter {E F : Set Tape} (h : PiThree B E) (t : PiThree B F) :
    PiThree B (E ∩ F) := by
  obtain ⟨p,u,e⟩ := h
  obtain ⟨q,v,f⟩ := t
  have z := (u.sub (.pair (projL .left) (projL .right))).or
    (v.sub (.pair (projR .left) (projR .right)))
  refine ⟨_,z,fun r => ?_⟩
  simp only [mem_inter_iff,e,f,Nat.unpair_pair,not_or]
  constructor
  · rintro ⟨g,k⟩ i
    obtain ⟨a,b⟩ := g i.unpair.1
    obtain ⟨c,d⟩ := k i.unpair.2
    exact ⟨Nat.pair a c,by simpa using And.intro b d⟩
  intro k
  constructor
  · intro i
    obtain ⟨j,a,_⟩ := k (Nat.pair i 0)
    exact ⟨j.unpair.1,by simpa only [Nat.unpair_pair] using a⟩
  intro i
  obtain ⟨j,_,a⟩ := k (Nat.pair 0 i)
  exact ⟨j.unpair.2,by simpa only [Nat.unpair_pair] using a⟩

theorem PiThree.congr {E F : Set Tape} (h : PiThree B E) (e : ∀ r, r ∈ E ↔ r ∈ F) :
    PiThree B F := (Set.ext e : E = F) ▸ h

end CohenWords
