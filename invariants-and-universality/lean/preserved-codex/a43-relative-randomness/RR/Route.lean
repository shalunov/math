import RR.Glue
open Set MeasureTheory RR.Enum RR.Transport RR.Cube RR.Laws
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.MissingMass
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.Chapter8.ClassHitTests (rawXor rawXor_translate_cont)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.FiniteHead
open scoped Classical ENNReal
namespace RR.Extract
noncomputable section

def key (n m d : ℕ) := Nat.pair (Nat.pair n m) d
def stage (p : ℕ) := p.unpair.1.unpair.1
def layer (p : ℕ) := p.unpair.1.unpair.2

def first (n : ℕ) (i : ℕ) :=
  if i.unpair.1 = n+1 then 2*i.unpair.2+1 else 2*(2*i)

def readFirst (X : Record) (p : ℕ) : Record := {j |
  Nat.pair 1 (Nat.pair (first (stage p) j.unpair.1) j.unpair.2) ∈ X}

def readSecond (X : Record) (p : ℕ) : Record := {j |
  (j.unpair.1 < stage p+1 ∧ j.unpair.2 = tapeNat p.unpair.2.testBit j.unpair.1) ∨
  (¬j.unpair.1 < stage p+1 ∧
    Nat.pair 1 (Nat.pair (2*(2*j.unpair.1+1)) j.unpair.2) ∈ X)}

def build (X : Record) (p : ℕ) :=
  columns (columns (Universal.proj 0 X) (readFirst X p)) (readSecond X p)
def events (X : Record) (p : ℕ) := Universal.pull (build X p) (layer p)

theorem compose {F G : Record → ℕ → Record}
    (f : Test (fun X p => p.unpair.2 ∈ F X p.unpair.1))
    (g : Test (fun X p => p.unpair.2 ∈ G X p.unpair.1)) :
    Test (fun X p => p.unpair.2 ∈ columns (F X p.unpair.1) (G X p.unpair.1)) := by
  have a := f.sub fun _ => .pair .left (projR .right)
  have b := g.sub fun _ => .pair .left (projR .right)
  simp only [Nat.unpair_pair] at a b
  exact ((test_check fun _ => Check.eq (projL .right) (.const 0)).and a).or
    ((test_check fun _ => Check.eq (projL .right) (.const 1)).and b)

theorem events_test : Test events := by
  have a : Test (fun X p => p.unpair.2 ∈ readFirst X p.unpair.1) := by
    have f : Num (fun i => first (stage i.unpair.1) i.unpair.2.unpair.1) := by
      intro O
      convert (Check.eq (O:=O) (projL (projL .right)) (.sum (projL (projL .left)) (.const 1))).branch
        (.sum (product (.const 2) (projR (projL .right))) (.const 1))
        (product (.const 2) (product (.const 2) (projL .right))) using 1
      funext i
      by_cases u : i.unpair.2.unpair.1.unpair.1 = stage i.unpair.1+1 <;> simp [first,stage] at u ⊢ <;> simp [u]
    exact test_mem fun O => .pair (.const 1) (.pair (f O) (projR .right))
  have b : Test (fun X p => p.unpair.2 ∈ readSecond X p.unpair.1) := by
    have d : Dec (fun p => p.unpair.2.unpair.1 < stage p.unpair.1 + 1) :=
      fun _ => Check.lt (projL .right) (.sum (projL (projL .left)) (.const 1))
    exact (test_check (fun O => (d O).and
      (Check.eq (projR .right) (digit_r (projR .left) (projL .right))))).or
      ((test_check fun O => (d O).not).and (test_mem fun _ => .pair (.const 1)
        (.pair (product (.const 2) (.sum (product (.const 2) (projL .right)) (.const 1)))
          (projR .right))))
  apply Operator.query (F:=fun Y => {i | Universal.pull Y i})
    (P:=fun X p j => j ∈ build X p) Universal.pull_test (fun _ => projR .left)
  exact compose (F:=fun X p => columns (Universal.proj 0 X) (readFirst X p)) (compose (F:=fun X _ => Universal.proj 0 X)
    (test_mem fun _ => .pair (.const 0) .right) a) b

def through (A : Record) (n m d : ℕ) := Mass.event events A (key n m d)
def fill (n d : ℕ) (η : Tape) := Separation.overwrite (n+1) (Nat.testBit d,η)

theorem route (A : Record) (n m d : ℕ) (v w : Tape) :
    join (v,w) ∈ through A n m d ↔
      (replaceRow n (split v).1 w,fill n d (split v).2) ∈ Universal.joint A m := by
  let X := columns A (graph (join (v,w)))
  have f : readFirst X (key n m d) = graph (replaceRow n (split v).1 w) := by
    ext j
    simp only [readFirst,stage,key,Nat.unpair_pair,X,Set.mem_ofPred_eq,col_one,graph_pair]
    change _ ↔ j.unpair.2 = tapeNat (replaceRow n (split v).1 w) j.unpair.1
    by_cases l : j.unpair.1.unpair.1 = n+1
    · simp only [first,l,ite_true,replaceRow,tapeNat]
      exact congrArg (fun p : Tape × Tape => j.unpair.2 = (p.2 j.unpair.1.unpair.2).toNat)
        (split_join (v,w)) |>.to_iff
    simp only [first,l,ite_false,replaceRow,tapeNat]
    exact congrArg (fun p : Tape × Tape => j.unpair.2 = (p.1 (2*j.unpair.1)).toNat)
      (split_join (v,w)) |>.to_iff
  have b : readSecond X (key n m d) = graph (fill n d (split v).2) := by
    ext j
    simp only [readSecond,stage,key,Nat.unpair_pair,X,Set.mem_ofPred_eq,col_one,graph_pair]
    change _ ↔ j.unpair.2 = tapeNat (fill n d (split v).2) j.unpair.1
    by_cases h : j.unpair.1 < n+1
    · simp [fill,Separation.overwrite,h,tapeNat]
    simp only [h,false_and,false_or,not_false_eq_true,true_and,fill,Separation.overwrite,ite_false,tapeNat]
    exact congrArg (fun p : Tape × Tape => j.unpair.2 = (p.1 (2*j.unpair.1+1)).toNat)
      (split_join (v,w)) |>.to_iff
  change events X (key n m d) ↔ _
  unfold events build
  rw [f,b]
  simp only [X,Universal.left,layer,key,Nat.unpair_pair,
    Universal.joint,Universal.pairInput,Set.mem_ofPred_eq]

end
end RR.Extract
