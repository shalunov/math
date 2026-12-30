import FirstJump.Prescribed.Consequence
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

open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_at)
open InvariantsUniversality.JPCube (exists_prefix)
open Encodable

/-- Dense c.e. opens in the native chapter representation. -/
def DenseOpens (z g : Tape) :=
  ∀ p : ℕ →. ℕ, Nat.RecursiveIn (tapeOracle z) p → ∀ n,
    Dense (oracleEnumeratedLevel p n) → g ∈ oracleEnumeratedLevel p n

def OneGeneric (b g : Tape) :=
  ∀ p : ℕ →. ℕ, Nat.RecursiveIn (tapeOracle b) p → ∀ n,
    g ∈ oracleEnumeratedLevel p n ∨
    ∃ k, Disjoint (PiNat.cylinder g k) (oracleEnumeratedLevel p n)

theorem fits_iff (x : Tape) (w : ℕ) :
    Fits x w ↔ x ∈ PiNat.cylinder w.unpair.2.testBit w.unpair.1 := by
  rw [PiNat.mem_cylinder_iff]
  exact ⟨fun h i e => tape_eq (h i e),fun h i e => congrArg Bool.toNat (h i e)⟩

theorem native_open (p : Semi (tapeOracle b) P) :
    ∃ f : ℕ →. ℕ, Nat.RecursiveIn (tapeOracle b) f ∧ ∀ x, x ∈ oracleEnumeratedLevel f 0 ↔ Meets P x := by
  obtain ⟨f,d,h⟩ := RR.Prediction.guard (p.sub .right)
    (prefix_r (projR .right) (projL .right))
  refine ⟨f,d,fun x => ?_⟩
  simp only [oracleEnumeratedLevel,Set.mem_ofPred_eq,h,Nat.unpair_pair,encode_injective.eq_iff]
  constructor
  · rintro ⟨i,w,⟨q,rfl⟩,r⟩
    rw [rawCylinder_at] at r
    exact ⟨i,(fits_iff _ _).mpr r,q⟩
  rintro ⟨i,r,q⟩
  exact ⟨i,_,⟨q,rfl⟩,by rw [rawCylinder_at]; exact (fits_iff _ _).mp r⟩

theorem dense_input (h : DenseOpens y g) : MeetsDense y g := by
  intro P p e
  obtain ⟨f,d,v⟩ := native_open p
  apply (v g).mp
  apply h f d 0
  rw [dense_iff_inter_open]
  intro U u t
  obtain ⟨x,hx⟩ := t
  obtain ⟨n,_,l⟩ := exists_prefix u hx 0
  obtain ⟨w,k,q⟩ := cover x n
  obtain ⟨z,r,s⟩ := e w
  have a : z ∈ PiNat.cylinder x n := by
    rw [← k,PiNat.mem_cylinder_iff]
    exact fun i h => tape_eq ((r i h).trans (q i h).symm)
  exact ⟨z,l a,(v z).mpr s⟩

theorem represented (f : ℕ →. ℕ) (p : Nat.RecursiveIn (tapeOracle b) f) (n : ℕ) :
    ∃ P, Semi (tapeOracle b) P ∧ ∀ x, x ∈ oracleEnumeratedLevel f n ↔ Meets P x := by
  let P := fun w : ℕ => ∃ i, encode (tapePrefix w.unpair.2.testBit w.unpair.1) ∈ f (Nat.pair n i)
  refine ⟨P,?_,fun x => ?_⟩
  · obtain ⟨e,h⟩ := (tape_evaluator_exact b f).mp p
    simp only [P,← h,← records_exact,records]
    apply semi_ex
    apply semi_ex
    exact semi_check ((check_valid .right).and
      (check_row .right (.const _) (.pair (.const n) (projR .left))
        (prefix_r (projR (projL .left)) (projL (projL .left)))))
  constructor
  · rintro ⟨i,w,u,a⟩
    obtain ⟨v,e,r⟩ := cover x w.length
    have t := prefix_eq (fun j l => tape_eq (r j l))
    refine ⟨v,r,i,?_⟩
    rwa [← t,e,(show tapePrefix x w.length = w from a)]
  rintro ⟨w,r,i,e⟩
  exact ⟨i,_,e,by rw [rawCylinder_at];exact (fits_iff _ _).mp r⟩

theorem genuine (h : Generic b g) : OneGeneric b g := by
  intro f d n
  obtain ⟨P,p,e⟩ := represented f d n
  rcases h P p with r|⟨w,a,q⟩
  · exact .inl ((e g).mpr r)
  refine .inr ⟨w.unpair.1,Set.disjoint_left.mpr ?_⟩
  intro x l u
  exact q x (fun i r => (congrArg Bool.toNat (PiNat.mem_cylinder_iff.mp l i r)).trans (a i r))
    ((e x).mp u)

theorem section_seven (iv : BorelInterval) {f : Tape → Tape} (hf : Measurable f)
    (hi : RR.Invariant f) (h : StrictInterval f) :
    RR.Cone (fun b => ∀ y, actualDegree (f b) = actualDegree y →
      ∀ g, DenseOpens (jumpTape y) g → OneGeneric b g ∧ Conclusion f b y g) := by
  obtain ⟨a,u⟩ := consequence iv hf hi h
  refine ⟨a,fun b l y t g p => ?_⟩
  have z := u b l y t g (dense_input p)
  exact ⟨genuine z.1,z⟩

end FirstJump.Prescribed
