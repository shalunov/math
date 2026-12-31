import CohenWords.Test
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

open Letter
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_at rawCylinder_open)
open InvariantsUniversality.Chapter8.MissingMass (join_continuous)
variable {Tst : ℕ → ℕ → Prop} {i w n j : ℕ}

open Encodable
variable {a b c d e h : ℕ → ℕ} {k m r : ℕ}

/-- A bounded certificate that the partial reverse computation has written
a prescribed binary word. Its time bound controls both tape uses. -/
def Writes (r k z n : ℕ) (x y : Tape) := ∃ m < 2^n,
  Fits (x ⊔ₜ y) (Nat.pair n m) ∧ ∀ i < k, ∃ t < n, Valid m.testBit t ∧
    row t (tag (exprAt r)) i (tapeNat z.testBit i)

def States (r k z n : ℕ) (x y : Tape) :=
  ∀ i < k, ∃ t < n, Valid (x ⊔ₜ y) t ∧ row t (tag (exprAt r)) i (tapeNat z.testBit i)

theorem writes_exact (r k z n : ℕ) (x y : Tape) :
    Writes r k z n x y ↔ States r k z n x y := by
  constructor
  · rintro ⟨m,_,u,t⟩ i g
    simp only [Fits,Nat.unpair_pair] at u
    obtain ⟨j,e,l,p⟩ := t i g
    exact ⟨j,e,valid_transfer l (fun a b => (u a (b.trans e)).symm),p⟩
  intro s
  obtain ⟨m,h,p⟩ := bit_cover (x ⊔ₜ y) n
  refine ⟨m,h,?_,fun i g => ?_⟩
  · simp only [Fits,Nat.unpair_pair]
    exact fun j l => congrArg Bool.toNat (p j l).symm
  obtain ⟨j,e,l,b⟩ := s i g
  exact ⟨j,e,valid_transfer l (fun a t => congrArg Bool.toNat (p a (t.trans e)).symm),b⟩

theorem writes_ever (r k z : ℕ) (x y : Tape) :
    (∃ n, Writes r k z n x y) ↔
      ∀ i < k, run r (data (x ⊔ₜ y)) i (tapeNat z.testBit i) := by
  simp only [writes_exact,run_iff,← records_exact,records,States]
  constructor
  · rintro ⟨n,p⟩ i l
    obtain ⟨t,_,h⟩ := p i l
    exact ⟨t,h⟩
  intro s
  choose t b using (fun j : Fin k => s j j.isLt)
  refine ⟨Finset.univ.sup t + 1,fun i g => ⟨t ⟨i,g⟩,
    Nat.lt_succ_of_le (Finset.le_sup (f:=t) (Finset.mem_univ _)),b _⟩⟩

theorem writes_check (r : ℕ) (u : R (tapeOracle A) a) (v : R (tapeOracle A) b)
    (p : R (tapeOracle A) c) (q : R (tapeOracle A) d) (s : R (tapeOracle A) e) :
    Check (tapeOracle A) (fun i => Writes r (a i) (b i) (c i) (d i).testBit (e i).testBit) := by
  unfold Writes
  apply Check.ex (twoPow p)
  apply Check.and (mask_fits (q.comp .left) (s.comp .left) (.pair (p.comp .left) .right))
  apply Check.all (u.comp .left)
  apply Check.ex (p.comp (projL .left))
  exact (valid_mask (projR (projL .left)) .right).and
    (check_row .right (.const _) (projR .left) (digit_r (v.comp (projL (projL .left))) (projR .left)))

def lock (j : ℕ) := j.unpair.2.unpair.1
def bins (j : ℕ) := j.unpair.2.unpair.2
def cell (k : ℕ) (y : Tape) := encode (tapePrefix y k)
def tagPair (j : ℕ) (x y : Tape) :=
  (bins j).testBit (Nat.pair (cell (lock j) x) (cell (lock j) y)) = true
def tagWord (j : ℕ) (y : Tape) := (bins j).testBit (cell (lock j) y) = true

/-- C uses the V-prefix as row index. L uses the actual reverse program r
with the full oracle x = A joined with V. -/
def Trial (l : Letter) (r j n : ℕ) (x y : Tape) :=
  match l with
  | C => lock j ≤ n ∧ tagPair j x y
  | L => ∃ z < 2^lock j, tagWord j z.testBit ∧ Writes r (lock j) z n x y

theorem trial_check (l : Letter) (r : ℕ) (u : R (tapeOracle A) a) (v : R (tapeOracle A) b)
    (p : R (tapeOracle A) c) (q : R (tapeOracle A) d) :
    Check (tapeOracle A) (fun i => Trial l r (a i) (b i) (c i).testBit (d i).testBit) := by
  have k := projL (projR u)
  have m := projR (projR u)
  cases l with
  | C => exact (Check.le k v).and (bit m (.pair (prefix_r p k) (prefix_r q k)))
  | L =>
    apply Check.ex (twoPow k)
    exact (bit (m.comp .left) (prefix_r .right (k.comp .left))).and
      (writes_check r (k.comp .left) .right (v.comp .left) (p.comp .left) (q.comp .left))

theorem trial_later {l : Letter} (s : n ≤ m) (t : Trial l r j n X Y) :
    Trial l r j m X Y := by
  cases l with
  | C => exact ⟨t.1.trans s,t.2⟩
  | L =>
    obtain ⟨z,b,u,h⟩ := t
    rw [writes_exact] at h
    refine ⟨z,b,u,(writes_exact _ _ _ _ _ _).mpr ?_⟩
    intro i a
    obtain ⟨w,g,k⟩ := h i a
    exact ⟨w,g.trans_le s,k⟩

theorem trial_local {x x' y y' : Tape} {l : Letter}
    (h : ∀ i < n, x i = x' i) (k : ∀ i < n, y i = y' i)
    (p : Trial l r j n x y) : Trial l r j n x' y' := by
  cases l with
  | C =>
    have t : lock j ≤ n := p.1
    refine ⟨t,?_⟩
    unfold tagPair cell
    rw [← prefix_eq (y:=x) (n:=lock j) (fun i u => h i (u.trans_le t)),
        ← prefix_eq (y:=y) (n:=lock j) (fun i u => k i (u.trans_le t))]
    exact p.2
  | L =>
    obtain ⟨z,b,a,m,t,g,u⟩ := p
    refine ⟨z,b,a,m,t,?_,u⟩
    simp only [Fits,Nat.unpair_pair] at g ⊢
    intro i r
    have e := (Nat.div_le_self i 2).trans_lt r
    simpa only [InvariantsUniversality.Chapter8.MissingMass.join,h (i/2) e,k (i/2) e,tapeNat] using g i r

end CohenWords
