import RR.Graph
import Mathlib.Computability.Primrec.List

open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
namespace RR.Compiler

/-- Primitive recursion without oracle access compiles to the actual book notion. -/
theorem prim {f : ℕ → ℕ} (h : Primrec f) (O : Set (ℕ →. ℕ)) :
    ActualTotalRecursiveIn O f := by
  replace h := Primrec.nat_iff.mp h
  induction h with
  | zero => exact .zero
  | succ => exact .succ
  | left => exact .left
  | right => exact .right
  | pair _ _ ih ik => exact ih.pair ik
  | comp _ _ ih ik => exact ih.comp ik
  | @prec f g _ _ hf hg =>
    apply loop (fun i n => Nat.rec (motive:=fun _ => ℕ) (f i)
      (fun j z => g (Nat.pair i (Nat.pair j z))) n)
      (fun i j z => g (Nat.pair i (Nat.pair j z))) hf _ (fun _ _ => rfl) .left .right
    simpa only [Nat.pair_unpair] using hg

/-- The stack is terminated by a dummy zero. The empty list signals failure. -/
def step (r k : ℕ) (s : List ℕ) : List ℕ :=
  if s.length = 0 then [] else
  if k < 5 then (if k = 4 then r else Nat.pair k 0) :: s else
  if k < 8 then
    if s.length < 3 then [] else
    Nat.pair k (Nat.pair s.headI s.tail.headI) :: s.tail.tail
  else if k = 8 then
    if s.length < 2 then [] else
    Nat.pair 8 (Nat.pair s.headI 0) :: s.tail
  else []

theorem step_pr : Primrec₂ (fun r : ℕ × ℕ => fun s => step r.1 r.2 s) := by
  unfold Primrec₂
  change Primrec (fun p : (ℕ × ℕ) × List ℕ => step p.1.1 p.1.2 p.2)
  unfold step
  have r : Primrec (fun p : (ℕ × ℕ) × List ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  have k : Primrec (fun p : (ℕ × ℕ) × List ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  have l : Primrec (fun p : (ℕ × ℕ) × List ℕ => p.2) := Primrec.snd
  have n := Primrec.list_length.comp l
  have v := Primrec.list_tail.comp l
  have a := Primrec.list_headI.comp l
  have b := Primrec.list_headI.comp v
  exact Primrec.ite (Primrec.eq.comp n (.const 0)) (.const [])
    (Primrec.ite (Primrec.nat_lt.comp k (.const 5))
      (Primrec.list_cons.comp (Primrec.ite (Primrec.eq.comp k (.const 4))
        r (Primrec₂.natPair.comp k (.const 0))) l)
      (Primrec.ite (Primrec.nat_lt.comp k (.const 8))
        (Primrec.ite (Primrec.nat_lt.comp n (.const 3)) (.const [])
          (Primrec.list_cons.comp (Primrec₂.natPair.comp k (Primrec₂.natPair.comp a b))
            (Primrec.list_tail.comp v)))
        (Primrec.ite (Primrec.eq.comp k (.const 8))
          (Primrec.ite (Primrec.nat_lt.comp n (.const 2)) (.const [])
            (Primrec.list_cons.comp (Primrec₂.natPair.comp (.const 8)
              (Primrec₂.natPair.comp a (.const 0))) v)) (.const []))))

def run (r : ℕ) (w : List ℕ) : List ℕ := w.foldr (step r) [0]

theorem run_pr : Primrec₂ run := by
  unfold Primrec₂
  exact Primrec.list_foldr (h:=fun p v => step p.1 v.1 v.2)
    Primrec.snd (Primrec.const [0])
    (Primrec.to₂ (step_pr.comp ((Primrec.fst.comp Primrec.fst).pair
      (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)))

def translate (n r : ℕ) :=
  let w := (Encodable.decode (α:=List ℕ) n).getD []
  let s := run r w
  if s.length = 2 then s.headI else tag .zero

theorem translate_pr : Primrec₂ translate := by
  unfold Primrec₂
  have h : Primrec (fun p : ℕ × ℕ =>
      run p.2 ((Encodable.decode (α:=List ℕ) p.1).getD [])) :=
    run_pr.comp Primrec.snd (Primrec.option_getD.comp (Primrec.decode.comp Primrec.fst)
      (Primrec.const []))
  exact Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp h) (Primrec.const 2))
    (Primrec.list_headI.comp h) (Primrec.const _)

def readTag (r c : Expr) := tag (substOracle c r)

theorem push (r c : Expr) (s : List ℕ) :
    (codeWord c).foldr (step (tag r)) (s ++ [0]) = readTag r c :: (s ++ [0]) := by
  induction c generalizing s with
  | zero | succ | left | right | oracle =>
    simp [codeWord,step,readTag,substOracle,tag]
  | mu a ih =>
    simp only [codeWord,List.foldr_cons,ih]
    simp [step,readTag,substOracle,tag]
  | pair a b ha hb | comp a b ha hb | prim a b ha hb =>
    simp only [codeWord,List.foldr_cons,List.foldr_append,hb,
      show readTag r b :: (s ++ [0]) = (readTag r b :: s) ++ [0] from rfl, ha]
    simp [step,readTag,substOracle,tag]

theorem parse_sound {w v : List ℕ} {n : ℕ} {c : Expr} (h : parse n w = some (c,v)) :
    w = codeWord c ++ v := by
  induction n generalizing w c v with
  | zero => simp [parse] at h
  | succ n ih =>
    cases w with
    | nil => simp [parse] at h
    | cons k w =>
      iterate 9
        cases k
        rotate_left
        rename_i k
      all_goals simp only [parse, Option.bind_eq_some_iff, Option.map_eq_some_iff,
        Option.some.injEq,Prod.mk.injEq,reduceCtorEq] at h
      all_goals first
        | (obtain ⟨rfl,rfl⟩ := h; rfl)
        | (obtain ⟨⟨a,u⟩,ha,⟨b,t⟩,hb,rfl,rfl⟩ := h
           dsimp only at hb
           rw [ih ha,ih hb]
           simp [codeWord])
        | (obtain ⟨⟨a,u⟩,ha,rfl,rfl⟩ := h
           rw [ih ha]
           rfl)

end RR.Compiler
