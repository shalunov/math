import RR.Stack
import IUYuMassQueries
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

/-- An arbitrary finite binary word is addressed by a length and a mask. -/
def Fits (x : Tape) (w : ℕ) :=
  ∀ i < w.unpair.1, tapeNat x i = tapeNat w.unpair.2.testBit i

def Meets (P : ℕ → Prop) (g : Tape) := ∃ w, Fits g w ∧ P w
def Everywhere (P : ℕ → Prop) := ∀ w, ∃ x, Fits x w ∧ Meets P x
def MeetsDense (z g : Tape) :=
  ∀ P, Semi (tapeOracle z) P → Everywhere P → Meets P g
def Generic (b g : Tape) :=
  ∀ P, Semi (tapeOracle b) P → Meets P g ∨ ∃ w, Fits g w ∧ ∀ x, Fits x w → ¬ Meets P x

theorem fits_self (w : ℕ) : Fits w.unpair.2.testBit w := fun _ _ => rfl

theorem cover (x : Tape) (n : ℕ) : ∃ w, w.unpair.1 = n ∧ Fits x w := by
  obtain ⟨m,_,h⟩ := bit_cover x n
  refine ⟨Nat.pair n m,by simp,?_⟩
  simp only [Fits,Nat.unpair_pair]
  exact fun i l => congrArg Bool.toNat (h i l).symm

theorem fits_mask (h : R O a) (u : R O c) :
    Check O (fun i => Fits (a i).testBit (c i)) :=
  Check.all (F:=fun i j => tapeNat (a i).testBit j = tapeNat (c i).unpair.2.testBit j)
    (projL u) (.eq (digit_r (h.comp .left) .right) (digit_r (projR (u.comp .left)) .right))

theorem fits_tape (h : ActualTuringLe x y) : Check (tapeOracle y) (Fits x) :=
  Check.all (F:=fun (i j : ℕ) => tapeNat x j = tapeNat i.unpair.2.testBit j)
    .left (.eq (.comp h .right) (digit_r (projR .left) .right))

theorem jump_decides (u : Semi (tapeOracle b) P) : Check (tapeOracle (jumpTape b)) P := by
  obtain ⟨T,d,e⟩ := u
  exact (jump_ex d).congr fun i => (e i).symm

def Compatible (P : ℕ → Prop) (w : ℕ) := ∃ x, Fits x w ∧ Meets P x
def sectionAt (P : ℕ → Prop) (i w : ℕ) := P (Nat.pair i w)

theorem compat (P : ℕ → Prop) (w : ℕ) :
    Compatible P w ↔ ∃ m u : ℕ, Fits m.testBit w ∧ Fits m.testBit u ∧ P u := by
  constructor
  · rintro ⟨x,h,u,a,p⟩
    obtain ⟨m,_,e⟩ := bit_cover x (w.unpair.1 + u.unpair.1)
    exact ⟨m,u,fun i l => (congrArg Bool.toNat (e i (by omega))).trans (h i l),
      fun i l => (congrArg Bool.toNat (e i (by omega))).trans (a i l),p⟩
  rintro ⟨m,u,h,a,p⟩
  exact ⟨_,h,u,a,p⟩

theorem compat_semi (p : Semi O P) : Semi O (Compatible P) := by
  apply Semi.congr _ (fun i => (compat P i).symm)
  apply semi_ex
  apply semi_ex
  exact (semi_check (fits_mask (projR .left) (projL .left))).and
    ((semi_check (fits_mask (projR .left) .right)).and (p.sub .right))

theorem family_semi (p : Semi O P) :
    Semi O (fun i => Compatible (sectionAt P i.unpair.1) i.unpair.2) := by
  apply Semi.congr _ (fun i => (compat _ _).symm)
  apply semi_ex
  apply semi_ex
  exact (semi_check (fits_mask (projR .left) (projR (projL .left)))).and
    ((semi_check (fits_mask (projR .left) .right)).and
      (p.sub (.pair (projL (projL .left)) .right)))

theorem prescribed_generic (l : ActualTuringLe b y) (h : MeetsDense (jumpTape y) g) :
    Generic b g := by
  intro P p
  let Q := fun i => P i ∨ ¬ Compatible P i
  have q : Check (tapeOracle (jumpTape y)) Q :=
    recursive_oracle_mono (jumpTape_mono l) ((jump_decides p).or (jump_decides (compat_semi p)).not)
  have d : Everywhere Q := by
    intro w
    by_cases e : Compatible P w
    · obtain ⟨x,r,u,k,r'⟩ := e
      exact ⟨x,r,u,k,.inl r'⟩
    exact ⟨_,fits_self w,w,fits_self w,.inr e⟩
  obtain ⟨w,z,e⟩ := h Q (semi_check q) d
  rcases e with u|u
  · exact .inl ⟨w,z,u⟩
  exact .inr ⟨w,z,fun x l p => u ⟨x,l,p⟩⟩

theorem decision (h : Generic b g) (p : Semi (tapeOracle b) P) :
    Check (tapeOracle (join (jumpTape b,g))) (fun i => Meets (sectionAt P i) g) := by
  let y := join (jumpTape b,g)
  have l : ActualTuringLe (jumpTape b) y := (join_projects _ _).1
  have r : ActualTuringLe g y := (join_projects _ _).2
  have u : Check (tapeOracle y) P := recursive_oracle_mono l (jump_decides p)
  have v : Check (tapeOracle y) (fun i => Compatible (sectionAt P i.unpair.1) i.unpair.2) :=
    recursive_oracle_mono l (jump_decides (family_semi p))
  let A := fun i w => Fits g w ∧ (sectionAt P i w ∨ ¬ Compatible (sectionAt P i) w)
  have d : Check (tapeOracle y) (fun i => A i.unpair.1 i.unpair.2) := by
    simpa only [A,sectionAt,Nat.pair_unpair] using ((fits_tape r).reindex .right).and (u.or v.not)
  have ex (i) : ∃ w, A i w := by
    have pi : Semi (tapeOracle b) (sectionAt P i) := p.sub (.pair (.const i) .id)
    rcases h _ pi with ⟨w,a,t⟩|⟨w,a,t⟩
    · exact ⟨w,a,.inl t⟩
    exact ⟨w,a,.inr fun ⟨x,r,g⟩ => t x r g⟩
  obtain ⟨f,hf,e⟩ := Semi.choose (P:=A) (semi_check d) ex
  exact (u.reindex (.pair .id hf)).congr fun i =>
    ⟨fun q => ⟨_,(e i).1,q⟩,fun q => (e i).2.resolve_right fun a => a ⟨_,(e i).1,q⟩⟩

end FirstJump.Prescribed
