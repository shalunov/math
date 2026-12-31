import CohenWords.Cuts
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

/-- A uniformly c.e. family of opens in the relative oracle B.
The witness enumerates pairs (index, cylinder code). -/
def Opens (B : Tape) (P : Tape → ℕ → Prop) :=
  ∃ E : ℕ → Prop, Semi (tapeOracle B) E ∧
    ∀ r i, P r i ↔ ∃ w, Fits r w ∧ E (Nat.pair i w)

def Refines (w u : ℕ) := u.unpair.1 ≤ w.unpair.1 ∧ Fits w.unpair.2.testBit u
theorem refines_check (h : R (tapeOracle B) f) (k : R (tapeOracle B) g) :
    Check (tapeOracle B) (fun i => Refines (f i) (g i)) :=
  (Check.le (projL k) (projL h)).and (fits_mask (projR h) k)
theorem refines_of {r : Tape} {w u : ℕ} (a : Fits r w) (b : Fits r u)
    (l : u.unpair.1 ≤ w.unpair.1) : Refines w u :=
  ⟨l,fun i e => (a i (e.trans_le l)).symm.trans (b i e)⟩
theorem fits_of {r : Tape} {w u : ℕ} (a : Fits r w) (b : Refines w u) : Fits r u :=
  fun i h => (a i (h.trans_le b.1)).trans (b.2 i h)

def By (E : ℕ → Prop) (i w : ℕ) := ∃ u, Refines w u ∧ E (Nat.pair i u)
theorem by_semi {E : ℕ → Prop} (h : Semi (tapeOracle B) E)
    (a : R (tapeOracle B) f) (b : R (tapeOracle B) g) :
    Semi (tapeOracle B) (fun i => By E (f i) (g i)) :=
  semi_ex ((semi_check (refines_check (b.comp .left) .right)).and
    (h.sub (.pair (a.comp .left) .right)))

theorem Opens.congr (h : Opens B P) (k : ∀ r i, P r i ↔ Q r i) : Opens B Q :=
  (show P = Q from funext fun r => funext fun i => propext (k r i)) ▸ h

theorem Opens.sub (h : Opens B P) (k : R (tapeOracle B) f) :
    Opens B (fun r i => P r (f i)) := by
  obtain ⟨E,p,t⟩ := h
  refine ⟨_,p.sub (.pair (k.comp .left) .right),?_⟩
  simp only [Function.comp_def,Nat.unpair_pair,t,implies_true]

theorem op_semi {H : ℕ → Prop} (h : Semi (tapeOracle B) H) :
    Opens B (fun _ i => H i) := by
  refine ⟨_,h.sub .left,fun r i => ?_⟩
  simp only [Nat.unpair_pair]
  obtain ⟨w,_,u⟩ := cover r 0
  exact ⟨fun k => ⟨w,u,k⟩,fun ⟨_,_,k⟩ => k⟩

theorem op_check {H : ℕ → Prop} (h : Check (tapeOracle B) H) :
    Opens B (fun _ i => H i) := op_semi (semi_check h)

theorem Opens.and (h : Opens B P) (k : Opens B Q) : Opens B (fun r i => P r i ∧ Q r i) := by
  obtain ⟨E,p,t⟩ := h
  obtain ⟨F,q,s⟩ := k
  refine ⟨_,(by_semi p .left .right).and (by_semi q .left .right),fun r i => ?_⟩
  simp only [Nat.unpair_pair,t,s]
  constructor
  · rintro ⟨⟨u,a,b⟩,⟨v,c,d⟩⟩
    obtain ⟨w,e,g⟩ := cover r (u.unpair.1 + v.unpair.1)
    exact ⟨w,g,⟨u,refines_of g a (by omega),b⟩,v,refines_of g c (by omega),d⟩
  rintro ⟨w,g,⟨u,a,b⟩,v,c,d⟩
  exact ⟨⟨u,fits_of g a,b⟩,v,fits_of g c,d⟩

theorem Opens.or (h : Opens B P) (k : Opens B Q) : Opens B (fun r i => P r i ∨ Q r i) := by
  obtain ⟨E,p,t⟩ := h
  obtain ⟨F,q,s⟩ := k
  refine ⟨_,p.or q,fun r i => ?_⟩
  simp only [t,s,and_or_left,exists_or]

theorem op_ex (h : Opens B (fun r n => U r n.unpair.1 n.unpair.2)) :
    Opens B (fun r i => ∃ j, U r i j) := by
  obtain ⟨E,p,t⟩ := h
  let V (i j : ℕ) := E (Nat.pair (Nat.pair i.unpair.1 j) i.unpair.2)
  have a : Semi (tapeOracle B) (fun i => ∃ j, V i j) :=
    semi_ex (p.sub (.pair (.pair (projL .left) .right) (projR .left)))
  refine ⟨_,a,fun r i => ?_⟩
  have l (j) := t r (Nat.pair i j)
  simp only [Nat.unpair_pair] at l
  simp only [V,l,Nat.unpair_pair]
  exact ⟨fun ⟨j,w,x,k⟩ => ⟨w,x,j,k⟩,fun ⟨w,x,j,k⟩ => ⟨j,w,x,k⟩⟩

theorem op_all (k : R (tapeOracle B) f) (h : Opens B (fun r n => U r n.unpair.1 n.unpair.2)) :
    Opens B (fun r i => ∀ j < f i, U r i j) := by
  obtain ⟨E,p,t⟩ := h
  let V (i j : ℕ) := By E (Nat.pair i.unpair.1 j) i.unpair.2
  have a : Semi (tapeOracle B) (fun i => ∀ j < f i.unpair.1, V i j) :=
    semi_all (k.comp .left) (by_semi p (.pair (projL .left) .right) (projR .left))
  refine ⟨_,a,fun r i => ?_⟩
  have l (j) := t r (Nat.pair i j)
  simp only [Nat.unpair_pair] at l
  simp only [V,l,Nat.unpair_pair]
  constructor
  · intro v
    choose d hd using (fun j : Fin (f i) => v j j.isLt)
    let n := Finset.univ.sup fun j => (d j).unpair.1
    obtain ⟨w,e,g⟩ := cover r n
    refine ⟨w,g,fun j b => ⟨d ⟨j,b⟩,refines_of g (hd _).1 ?_,(hd ⟨j,b⟩).2⟩⟩
    rw [e]
    exact Finset.le_sup (f:=fun j => (d j).unpair.1) (Finset.mem_univ _)
  rintro ⟨w,g,t⟩ j b
  obtain ⟨u,q,e⟩ := t j b
  exact ⟨u,fits_of g q,e⟩

end CohenWords
