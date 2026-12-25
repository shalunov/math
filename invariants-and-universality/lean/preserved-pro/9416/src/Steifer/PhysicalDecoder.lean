import Steifer.TwoRecords
open Set 
open InvariantsUniversality.SmoothFiber9416 (nativeRecursiveIn_pointwise_eq)
section

open Part
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

namespace ActualTotalRecursiveIn

variable {O : Set (ℕ→.ℕ)}

/-- Numeric lookup in the prefetched stack, entirely oracle-free.
Input is (window K, data, position i), nested with the outer K first. -/
theorem packedRootRegisterLookup {lookup : ℕ→ℕ→ℕ→ℕ}
    (hLookup : ∀ K data i,lookup K data i=
      (((fun n : ℕ=>n.unpair.1)^[K-(i+1)]) data).unpair.2) :
    ActualTotalRecursiveIn O (fun a=>lookup a.unpair.1 a.unpair.2.unpair.1 a.unpair.2.unpair.2) := by
  let r (a : ℕ) := (((fun n : ℕ=>n.unpair.1)^[a.unpair.1-(a.unpair.2.unpair.2+1)])
    a.unpair.2.unpair.1).unpair.2
  have hSub : ActualTotalRecursiveIn O (fun a=>a.unpair.1-(a.unpair.2.unpair.2+1)) := by
    apply nativeRecursiveIn_pointwise_eq (comp (O:=O) sub (pair left (comp succ (comp right right))))
    intro n
    simp [Function.comp_def]
  have hPrefix : ActualTotalRecursiveIn O r := by
    apply nativeRecursiveIn_pointwise_eq
      (comp right (comp (recursiveIn_iterated_step left) (pair (comp left right) hSub)))
    intro n
    simp [r,Function.comp_def]
  exact nativeRecursiveIn_pointwise_eq hPrefix (fun n=>congrArg Part.some (hLookup _ _ _).symm)

end ActualTotalRecursiveIn
end InvariantsUniversality.InvariantChoice.FiniteSlices
open Part
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

/-- Exact terminal data after a finite number of ordinary register
steps. The second coordinate is the clock, not an alleged proof of
termination. -/
def finiteRegisterClock (initial step : ℕ→ℕ) (a : ℕ) : ℕ :=
  (step^[a.unpair.2]) (initial a.unpair.1)

def finiteRegisterResult (initial step status output : ℕ→ℕ) (n : ℕ) : Part ℕ :=
  relativeLeastSuccess (status ∘ finiteRegisterClock initial step)
    (output ∘ finiteRegisterClock initial step) n

theorem finiteRegisterResult_recursiveIn {O : Set (ℕ→.ℕ)}
    {initial step status output : ℕ→ℕ}
    (hi : ActualTotalRecursiveIn O initial) (hs : ActualTotalRecursiveIn O step)
    (ht : ActualTotalRecursiveIn O status) (ho : ActualTotalRecursiveIn O output) :
    Nat.RecursiveIn O (finiteRegisterResult initial step status output) := by
  have hClock : ActualTotalRecursiveIn O (finiteRegisterClock initial step) := by
    apply nativeRecursiveIn_pointwise_eq (ActualTotalRecursiveIn.comp
      (recursiveIn_iterated_step hs) (ActualTotalRecursiveIn.pair
        (ActualTotalRecursiveIn.comp hi ActualTotalRecursiveIn.left) ActualTotalRecursiveIn.right))
    intro a
    simp [finiteRegisterClock]
  exact relativeLeastSuccess_recursiveIn (ActualTotalRecursiveIn.comp ht hClock)
    (ActualTotalRecursiveIn.comp ho hClock)

theorem finiteRegisterResult_exact {initial step status output : ℕ→ℕ}
    (hFreeze : ∀ x,status x=0→step x=x) (n a : ℕ) :
    a∈finiteRegisterResult initial step status output n ↔
      ∃ k,status ((step^[k]) (initial n))=0 ∧ output ((step^[k]) (initial n))=a := by
  unfold finiteRegisterResult
  rw [relativeLeastSuccess_mem_iff]
  · simp [finiteRegisterClock]
  · intro m t u ht hu
    have freeze {k j : ℕ} (hkj : k≤j) (hk : status ((step^[k]) (initial m))=0) :
        (step^[j]) (initial m)=(step^[k]) (initial m) := by
      have hm (c : ℕ) : (step^[c]) ((step^[k]) (initial m))=(step^[k]) (initial m) := by
        induction c with
        | zero => rfl
        | succ c ih => rw [Function.iterate_succ_apply',ih,hFreeze _ hk]
      calc
        _ = (step^[j-k+k]) (initial m) := by rw [Nat.sub_add_cancel hkj]
        _ = (step^[j-k]) ((step^[k]) (initial m)) := by rw [Function.iterate_add_apply]
        _ = _ := hm _
    simp only [finiteRegisterClock,Function.comp_def,Nat.unpair_pair] at ht hu ⊢
    rcases le_total t u with h|h
    · rw [freeze h ht]
    · rw [freeze h hu]

end InvariantsUniversality.InvariantChoice.FiniteSlices
open Part Function
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

/-- Total single-register terms. Their only free variable is the
literal numerical machine state. The language is independent of
any external oracle. -/
inductive RegTerm : Type
  | input
  | const (n : ℕ)
  | left (e : RegTerm)
  | right (e : RegTerm)
  | pair (e f : RegTerm)
  | succ (e : RegTerm)
  | pred (e : RegTerm)
  | add (e f : RegTerm)
  | sub (e f : RegTerm)
  | divide (base : ℕ) (h : 0<base) (e : RegTerm)
  | modulus (base : ℕ) (h : 0<base) (e : RegTerm)
  | snapshotLookup (window data pos : RegTerm)
  | branchZero (test yes no : RegTerm)
  | branchEq (e f yes no : RegTerm)
  | branchLt (e f yes no : RegTerm)

namespace RegTerm

def val : RegTerm→ℕ→ℕ
  | .input,n=>n
  | .const c,_=>c
  | .left e,n=>(e.val n).unpair.1
  | .right e,n=>(e.val n).unpair.2
  | .pair e f,n=>Nat.pair (e.val n) (f.val n)
  | .succ e,n=>e.val n+1
  | .pred e,n=>e.val n-1
  | .add e f,n=>e.val n+f.val n
  | .sub e f,n=>e.val n-f.val n
  | .divide b _ e,n=>e.val n/b
  | .modulus b _ e,n=>e.val n%b
  | .snapshotLookup window data pos,n=>
    (((fun x : ℕ=>x.unpair.1)^[window.val n-(pos.val n+1)]) (data.val n)).unpair.2
  | .branchZero test yes no,n=>if test.val n=0 then yes.val n else no.val n
  | .branchEq e f yes no,n=>if e.val n=f.val n then yes.val n else no.val n
  | .branchLt e f yes no,n=>if e.val n<f.val n then yes.val n else no.val n

theorem val_recursive {O : Set (ℕ→.ℕ)} (e : RegTerm) : ActualTotalRecursiveIn O e.val := by
  induction e with
  | input => exact ActualTotalRecursiveIn.id
  | const a => exact ActualTotalRecursiveIn.const a
  | left _ ih => exact ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.left ih
  | right _ ih => exact ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.right ih
  | pair _ _ ih ih' => exact ActualTotalRecursiveIn.pair ih ih'
  | succ _ ih => exact ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.succ ih
  | pred _ ih => exact ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.pred ih
  | add _ _ ih ih' => exact ActualTotalRecursiveIn.sum ih ih'
  | sub _ _ ih ih' => exact ActualTotalRecursiveIn.diff ih ih'
  | divide _ h _ ih => exact ActualTotalRecursiveIn.comp (ActualTotalRecursiveIn.divideConst h) ih
  | modulus _ h _ ih => exact ActualTotalRecursiveIn.comp (ActualTotalRecursiveIn.modConst h) ih
  | snapshotLookup window data pos hw hd hp =>
    let read (a d j : ℕ) := (((fun x : ℕ=>x.unpair.1)^[a-(j+1)]) d).unpair.2
    apply nativeRecursiveIn_pointwise_eq (ActualTotalRecursiveIn.comp
      (ActualTotalRecursiveIn.packedRootRegisterLookup (lookup:=read) (fun _ _ _=>rfl))
      (ActualTotalRecursiveIn.pair hw (ActualTotalRecursiveIn.pair hd hp)))
    intro n
    simp [read,val]
  | branchZero _ _ _ ht hy hn => exact ActualTotalRecursiveIn.branchZero ht hy hn
  | branchEq e f y n he hf hy hn =>
    apply nativeRecursiveIn_pointwise_eq (ActualTotalRecursiveIn.branchZero (ActualTotalRecursiveIn.sum (ActualTotalRecursiveIn.diff he hf) (ActualTotalRecursiveIn.diff hf he)) hy hn)
    intro u
    change Part.some (if e.val u-f.val u+(f.val u-e.val u)=0 then y.val u else n.val u)=
      Part.some (if e.val u=f.val u then y.val u else n.val u)
    have hh : e.val u-f.val u+(f.val u-e.val u)=0 ↔ e.val u=f.val u := by omega
    rw [if_congr hh rfl rfl]
  | branchLt e f y n he hf hy hn =>
    apply nativeRecursiveIn_pointwise_eq (ActualTotalRecursiveIn.branchZero (ActualTotalRecursiveIn.lessThan he hf) hn hy)
    intro u
    change Part.some (if (if e.val u<f.val u then 1 else 0)=0 then n.val u else y.val u)=
      Part.some (if e.val u<f.val u then y.val u else n.val u)
    by_cases h : e.val u<f.val u <;> simp [h]

abbrev lit := RegTerm.const
abbrev N := RegTerm.input
abbrev p₁ := RegTerm.left
abbrev p₂ := RegTerm.right
abbrev vPair := RegTerm.pair
abbrev eq := RegTerm.branchEq
abbrev lt := RegTerm.branchLt
abbrev z := RegTerm.branchZero

/-- A finite selector compiles to nested tests; invalid tags are
sent to one explicit default. -/
def select (tag : RegTerm) (xs : List (ℕ×RegTerm)) (fallback : RegTerm) : RegTerm :=
  xs.foldr (fun x out=>.branchEq tag (.const x.1) x.2 out) fallback

@[simp] theorem val_select_nil (tag fallback : RegTerm) (n : ℕ) :
    (select tag [] fallback).val n=fallback.val n := rfl

@[simp] theorem val_select_cons (tag fallback : RegTerm) (k : ℕ) (e : RegTerm) (rest : List (ℕ×RegTerm))
    (n : ℕ) :
    (select tag ((k,e)::rest) fallback).val n=
      if tag.val n=k then e.val n else (select tag rest fallback).val n := rfl

end RegTerm

theorem registerTermProgram_recursive (init step status output : RegTerm) :
    Nat.RecursiveIn ∅ (finiteRegisterResult init.val step.val status.val output.val) :=
  finiteRegisterResult_recursiveIn init.val_recursive step.val_recursive status.val_recursive output.val_recursive

end InvariantsUniversality.InvariantChoice.FiniteSlices

open Part Function
namespace InvariantsUniversality.InvariantChoice.FiniteSlices
namespace SnapshotRegister

open RegTerm (lit N p₁ p₂ vPair eq lt z)

def pack : List ℕ→ℕ
  | []=>0
  | a::l=>Nat.pair a (pack l)

def termPack : List RegTerm→RegTerm
  | []=>lit 0
  | a::l=>vPair a (termPack l)

@[simp] theorem termPack_val (l : List RegTerm) (n : ℕ) :
    (termPack l).val n=pack (l.map (fun r=>r.val n)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [termPack,pack,RegTerm.val,ih]

def field (e : RegTerm) : ℕ→RegTerm
  | 0 => p₁ e
  | k+1 => field (p₂ e) k

def job (tag : ℕ) (payload : List ℕ) : ℕ := Nat.pair tag (pack payload)
def tJob (tag : ℕ) (payload : List RegTerm) : RegTerm := vPair (lit tag) (termPack payload)
def ret (r : ℕ) : ℕ := Nat.pair 0 r
def tRet (r : RegTerm) : RegTerm := vPair (lit 0) r
def push (d stack : ℕ) : ℕ := (Nat.pair d stack)+1
def tPush (d stack : RegTerm) : RegTerm := .succ (vPair d stack)
def cfg (env stack ctrl : ℕ) : ℕ := Nat.pair (Nat.pair env stack) ctrl
def tCfg (env stack ctrl : RegTerm) : RegTerm := vPair (vPair env stack) ctrl

abbrev env : RegTerm := p₁ (p₁ N)
abbrev stk : RegTerm := p₂ (p₁ N)
abbrev ctrl : RegTerm := p₂ N
abbrev tag : RegTerm := p₁ ctrl
abbrev payload : RegTerm := p₂ ctrl
abbrev arg (j : ℕ) : RegTerm := field payload j
abbrev fuel0 : RegTerm := p₁ (p₂ (p₁ env))
abbrev cap : RegTerm := p₂ (p₂ (p₁ env))
abbrev snapshot : RegTerm := p₂ env
abbrev stackTop : RegTerm := p₁ (.pred stk)
abbrev stackTail : RegTerm := p₂ (.pred stk)
abbrev frameTag : RegTerm := p₁ stackTop
abbrev frameArg (j : ℕ) : RegTerm := field (p₂ stackTop) j
abbrev reply : RegTerm := payload

abbrev go (cmd : RegTerm) : RegTerm := tCfg env stk cmd
abbrev await (cmd fr : RegTerm) : RegTerm := tCfg env (tPush fr stk) cmd
abbrev resumeWith (cmd : RegTerm) : RegTerm := tCfg env stackTail cmd
abbrev resumeAwait (cmd fr : RegTerm) : RegTerm := tCfg env (tPush fr stackTail) cmd

abbrev R (side path i : ℕ) : ℕ := job 1 [side,path,i]
abbrev E (side path fuel expr i : ℕ) : ℕ := job 2 [side,path,fuel,expr,i]
abbrev S (side path fuel expr i start count : ℕ) : ℕ := job 3 [side,path,fuel,expr,i,start,count]
abbrev D (n path : ℕ) : ℕ := job 4 [n,path]
abbrev V (n path count f t : ℕ) : ℕ := job 5 [n,path,count,f,t]

abbrev tRead (side path i : RegTerm) : RegTerm := tJob 1 [side,path,i]
abbrev tEval (side path fuel expr i : RegTerm) : RegTerm := tJob 2 [side,path,fuel,expr,i]
abbrev tSearch (side path fuel expr i start count : RegTerm) : RegTerm :=
  tJob 3 [side,path,fuel,expr,i,start,count]
abbrev tDecode (n path : RegTerm) : RegTerm := tJob 4 [n,path]
abbrev tVote (n path count f t : RegTerm) : RegTerm := tJob 5 [n,path,count,f,t]

/-- Read-only ground-side instruction. Shifted tapes extend a
reversed path code, never an implicit higher-order oracle. -/
def readStep (expr : ℕ) : RegTerm :=
  let side := arg 0
  let path := arg 1
  let i := arg 2
  z path
    (go (tRet (lt i cap
      (.succ (z side (p₁ (.snapshotLookup cap snapshot i)) (p₂ (.snapshotLookup cap snapshot i))))
      (lit 0))))
    (go (tEval side (p₂ (.pred path)) fuel0 (lit expr) (vPair (p₁ (.pred path)) i)))

/-- Instruction dispatch for the literal finite-clock arithmetic
expression, with its syntax tagged as an ordinary numerical tree. -/
def evalStep : RegTerm :=
  let side := arg 0
  let path := arg 1
  let clock := arg 2
  let expr := arg 3
  let i := arg 4
  let k := .pred clock
  let leftExpr := p₁ (p₂ expr)
  let rightExpr := p₂ (p₂ expr)
  z clock (go (tRet (lit 0))) (RegTerm.select (p₁ expr)
    [ (0,go (tRet (lit 1))),
      (1,go (tRet (.succ (.succ i)))),
      (2,go (tRet (.succ (p₁ i)))),
      (3,go (tRet (.succ (p₂ i)))),
      (4,go (tRead side path i)),
      (5,await (tEval side path k leftExpr i) (tJob 1 [side,path,k,rightExpr,i])),
      (6,await (tEval side path k rightExpr i) (tJob 3 [side,path,k,leftExpr])),
      (7,z (p₂ i)
          (go (tEval side path k leftExpr (p₁ i)))
          (await (tEval side path k expr (vPair (p₁ i) (.pred (p₂ i))))
            (tJob 4 [side,path,k,rightExpr,p₁ i,.pred (p₂ i)]))),
      (8,go (tSearch side path k (p₂ expr) i (lit 0) clock)) ]
    (go (tRet (lit 0))))

def searchStep : RegTerm :=
  let side := arg 0
  let path := arg 1
  let fuel := arg 2
  let expr := arg 3
  let i := arg 4
  let start := arg 5
  let count := arg 6
  z count (go (tRet (lit 0)))
    (await (tEval side path fuel expr (vPair i start))
      (tJob 5 [side,path,fuel,expr,i,start,.pred count]))

def decodeStep : RegTerm :=
  let n := arg 0
  let path := arg 1
  z n (await (tRead (lit 0) path (lit 0)) (tJob 6 [path]))
      (go (tVote (.pred n) path (lit 64) (lit 0) (lit 0)))

def voteStep : RegTerm :=
  let n := arg 0
  let path := arg 1
  let count := arg 2
  let f := arg 3
  let t := arg 4
  z count (go (tRet (lt t (lit 33) (lt f (lit 33) (lit 0) (lit 1)) (lit 2))))
    (await (tDecode n (tPush (.pred count) path)) (tJob 8 [n,path,.pred count,f,t]))

def finishWith (term : RegTerm) : RegTerm := resumeWith (tRet term)
def isBinary (q yes no : RegTerm) : RegTerm := eq q (lit 1) yes (eq q (lit 2) yes no)

def returnStep : RegTerm :=
  z stk N (RegTerm.select frameTag
   [ (1,z reply (finishWith (lit 0))
       (resumeAwait
         (tEval (frameArg 0) (frameArg 1) (frameArg 2) (frameArg 3) (frameArg 4))
         (tJob 2 [reply]))),
     (2,z reply (finishWith (lit 0)) (finishWith (.succ (vPair (.pred (frameArg 0)) (.pred reply))))),
     (3,z reply (finishWith (lit 0))
       (resumeWith (tEval (frameArg 0) (frameArg 1) (frameArg 2) (frameArg 3) (.pred reply)))),
     (4,z reply (finishWith (lit 0))
       (resumeWith (tEval (frameArg 0) (frameArg 1) (frameArg 2) (frameArg 3)
         (vPair (frameArg 4) (vPair (frameArg 5) (.pred reply)))))),
     (5,z reply (finishWith (lit 0)) (eq reply (lit 1)
       (finishWith (.succ (frameArg 5)))
       (resumeWith (tSearch (frameArg 0) (frameArg 1) (frameArg 2) (frameArg 3) (frameArg 4)
         (.succ (frameArg 5)) (frameArg 6))))),
     (6,isBinary reply
       (resumeAwait (tRead (lit 1) (frameArg 0) (lit 0)) (tJob 7 [reply]))
       (finishWith (lit 0))),
     (7,isBinary reply (finishWith (eq reply (frameArg 0) (lit 1) (lit 2))) (finishWith (lit 0))),
     (8,resumeWith (tVote (frameArg 0) (frameArg 1) (frameArg 2)
       (eq reply (lit 1) (.succ (frameArg 3)) (frameArg 3))
       (eq reply (lit 2) (.succ (frameArg 4)) (frameArg 4)))) ]
   (finishWith (lit 0)))

def stepTerm (expr : ℕ) : RegTerm :=
  RegTerm.select tag
    [(0,returnStep),(1,readStep expr),(2,evalStep),(3,searchStep),(4,decodeStep),(5,voteStep)]
    (go (tRet (lit 0)))

def initialTerm : RegTerm := tCfg N (lit 0) (tDecode (p₁ (p₁ N)) (lit 0))
def statusTerm : RegTerm := z stk (z tag (lit 0) (lit 1)) (lit 1)
def outputTerm : RegTerm := payload

def step (expr : ℕ) : ℕ→ℕ := (stepTerm expr).val

theorem machineResult_recursive (expr : ℕ) :
    Nat.RecursiveIn ∅ (finiteRegisterResult initialTerm.val (step expr) statusTerm.val outputTerm.val) :=
  registerTermProgram_recursive initialTerm (stepTerm expr) statusTerm outputTerm

end SnapshotRegister
end InvariantsUniversality.InvariantChoice.FiniteSlices

open Part Function
namespace InvariantsUniversality.InvariantChoice.FiniteSlices.SnapshotRegister

def inputCode (n F K data : ℕ) : ℕ := Nat.pair (Nat.pair n (Nat.pair F K)) data
def groundRead (K data sd i : ℕ) : ℕ :=
  if i<K then
    let v := (((fun x : ℕ=>x.unpair.1)^[K-(i+1)]) data).unpair.2
    (if sd=0 then v.unpair.1 else v.unpair.2)+1
  else 0
abbrev leaf (k : ℕ) : ℕ := Nat.pair k 0
abbrev node (k a b : ℕ) : ℕ := Nat.pair k (Nat.pair a b)
abbrev muNode (a : ℕ) : ℕ := Nat.pair 8 a

section MachineStepEquations

set_option linter.unusedSimpArgs false

macro "machine_simp" : tactic =>
  `(tactic| simp [step,stepTerm,readStep,evalStep,searchStep,decodeStep,voteStep,returnStep,
      initialTerm,statusTerm,outputTerm,cfg,job,ret,push,pack,tCfg,tJob,tRet,tPush,field,
      RegTerm.val,inputCode,groundRead,isBinary,finishWith,Nat.succ_eq_add_one])

@[simp] theorem step_read_base (m n F K data stk sd i : ℕ) :
    step m (cfg (inputCode n F K data) stk (R sd 0 i)) =
      cfg (inputCode n F K data) stk (ret (groundRead K data sd i)) := by machine_simp

@[simp] theorem step_read_extend (m n F K data stk sd i s p : ℕ) :
    step m (cfg (inputCode n F K data) stk (R sd (push s p) i)) =
      cfg (inputCode n F K data) stk (E sd p F m (Nat.pair s i)) := by machine_simp

@[simp] theorem step_eval_fuel_zero (m g stk sd p c i : ℕ) :
    step m (cfg g stk (E sd p 0 c i))=cfg g stk (ret 0) := by machine_simp

theorem step_eval_leaf_zero (m g stk sd p k i : ℕ) :
    step m (cfg g stk (E sd p (k+1) (leaf 0) i))=cfg g stk (ret 1) := by machine_simp

theorem step_eval_leaf_succ (m g stk sd p k i : ℕ) :
    step m (cfg g stk (E sd p (k+1) (leaf 1) i))=cfg g stk (ret (i+1+1)) := by machine_simp

theorem step_eval_leaf_left (m g stk sd p k i : ℕ) :
    step m (cfg g stk (E sd p (k+1) (leaf 2) i))=cfg g stk (ret (i.unpair.1+1)) := by machine_simp

theorem step_eval_leaf_right (m g stk sd p k i : ℕ) :
    step m (cfg g stk (E sd p (k+1) (leaf 3) i))=cfg g stk (ret (i.unpair.2+1)) := by machine_simp

theorem step_eval_leaf_read (m g stk sd p k i : ℕ) :
    step m (cfg g stk (E sd p (k+1) (leaf 4) i))=cfg g stk (R sd p i) := by machine_simp

theorem step_eval_pair (m g stk sd p k a b i : ℕ) :
    step m (cfg g stk (E sd p (k+1) (node 5 a b) i))=
      cfg g (push (job 1 [sd,p,k,b,i]) stk) (E sd p k a i) := by machine_simp

theorem step_eval_comp (m g stk sd p k a b i : ℕ) :
    step m (cfg g stk (E sd p (k+1) (node 6 a b) i))=
      cfg g (push (job 3 [sd,p,k,a]) stk) (E sd p k b i) := by machine_simp

theorem step_eval_prim_zero (m g stk sd p k a b x : ℕ) :
    step m (cfg g stk (E sd p (k+1) (node 7 a b) (Nat.pair x 0)))=
      cfg g stk (E sd p k a x) := by machine_simp

theorem step_eval_prim_succ (m g stk sd p k a b x n : ℕ) :
    step m (cfg g stk (E sd p (k+1) (node 7 a b) (Nat.pair x (n+1))))=
      cfg g (push (job 4 [sd,p,k,b,x,n]) stk) (E sd p k (node 7 a b) (Nat.pair x n)) := by machine_simp

theorem step_eval_mu (m g stk sd p k a i : ℕ) :
    step m (cfg g stk (E sd p (k+1) (muNode a) i))=
      cfg g stk (S sd p k a i 0 (k+1)) := by machine_simp

theorem step_search_zero (m g stk sd p k a i j : ℕ) :
    step m (cfg g stk (S sd p k a i j 0))=cfg g stk (ret 0) := by machine_simp

theorem step_search_succ (m g stk sd p k a i j r : ℕ) :
    step m (cfg g stk (S sd p k a i j (r+1)))=
      cfg g (push (job 5 [sd,p,k,a,i,j,r]) stk) (E sd p k a (Nat.pair i j)) := by machine_simp

theorem step_pair_left (m g stk sd p k b i u : ℕ) :
    step m (cfg g (push (job 1 [sd,p,k,b,i]) stk) (ret u))=
      if u=0 then cfg g stk (ret 0)
      else cfg g (push (job 2 [u]) stk) (E sd p k b i) := by machine_simp

theorem step_pair_right (m g stk u v : ℕ) :
    step m (cfg g (push (job 2 [u]) stk) (ret v))=
      if v=0 then cfg g stk (ret 0)
      else cfg g stk (ret (Nat.pair (u-1) (v-1)+1)) := by machine_simp

theorem step_comp_resume (m g stk sd p k a u : ℕ) :
    step m (cfg g (push (job 3 [sd,p,k,a]) stk) (ret u))=
      if u=0 then cfg g stk (ret 0)
      else cfg g stk (E sd p k a (u-1)) := by machine_simp

theorem step_prim_resume (m g stk sd p k b x n u : ℕ) :
    step m (cfg g (push (job 4 [sd,p,k,b,x,n]) stk) (ret u))=
      if u=0 then cfg g stk (ret 0)
      else cfg g stk (E sd p k b (Nat.pair x (Nat.pair n (u-1)))) := by machine_simp

theorem step_search_resume (m g stk sd p k a i j r u : ℕ) :
    step m (cfg g (push (job 5 [sd,p,k,a,i,j,r]) stk) (ret u))=
      if u=0 then cfg g stk (ret 0)
      else if u=1 then cfg g stk (ret (j+1))
      else cfg g stk (S sd p k a i (j+1) r) := by machine_simp

theorem step_decode_zero (m g stk p : ℕ) :
    step m (cfg g stk (D 0 p))=cfg g (push (job 6 [p]) stk) (R 0 p 0) := by machine_simp

theorem step_decode_succ (m g stk n p : ℕ) :
    step m (cfg g stk (D (n+1) p))=cfg g stk (V n p 64 0 0) := by machine_simp

theorem step_leaf_left (m g stk p u : ℕ) :
    step m (cfg g (push (job 6 [p]) stk) (ret u))=
      if u=1 ∨ u=2 then cfg g (push (job 7 [u]) stk) (R 1 p 0)
      else cfg g stk (ret 0) := by
  machine_simp
  by_cases h1 : u=1 <;> by_cases h2 : u=2 <;> simp [h1,h2]

theorem step_leaf_right (m g stk u v : ℕ) :
    step m (cfg g (push (job 7 [u]) stk) (ret v))=
      if v=1 ∨ v=2 then cfg g stk (ret (if v=u then 1 else 2))
      else cfg g stk (ret 0) := by
  machine_simp
  by_cases h1 : v=1 <;> by_cases h2 : v=2 <;> simp [h1,h2]

theorem step_vote_zero (m g stk n p f t : ℕ) :
    step m (cfg g stk (V n p 0 f t))=
      cfg g stk (ret (if t<33 then (if f<33 then 0 else 1) else 2)) := by machine_simp

theorem step_vote_succ (m g stk n p k f t : ℕ) :
    step m (cfg g stk (V n p (k+1) f t))=
      cfg g (push (job 8 [n,p,k,f,t]) stk) (D n (push k p)) := by machine_simp

theorem step_vote_resume (m g stk n p k f t u : ℕ) :
    step m (cfg g (push (job 8 [n,p,k,f,t]) stk) (ret u))=
      cfg g stk (V n p k (if u=1 then f+1 else f) (if u=2 then t+1 else t)) := by machine_simp

theorem step_return_terminal (m g u : ℕ) :
    step m (cfg g 0 (ret u))=cfg g 0 (ret u) := by machine_simp

theorem initialTerm_exact (n F K data : ℕ) :
    initialTerm.val (inputCode n F K data)=cfg (inputCode n F K data) 0 (D n 0) := by machine_simp

theorem statusTerm_exact (g stk c : ℕ) :
    statusTerm.val (cfg g stk c)=0 ↔ stk=0∧c.unpair.1=0 := by
  machine_simp
  by_cases h : stk=0 <;> by_cases ha : c.unpair.1=0 <;> simp [h,ha]

theorem outputTerm_exact (g stk r : ℕ) :
    outputTerm.val (cfg g stk (ret r))=r := by machine_simp

theorem terminal_freezes (m x : ℕ) (h : statusTerm.val x=0) : step m x=x := by
  have hx : x=cfg x.unpair.1.unpair.1 x.unpair.1.unpair.2 x.unpair.2 := by simp [cfg,Nat.pair_unpair]
  have hC : x.unpair.1.unpair.2=0∧x.unpair.2.unpair.1=0 :=
    (statusTerm_exact _ _ _).mp (hx ▸ h)
  have hU : x.unpair.2=ret x.unpair.2.unpair.2 := by
    simp only [ret,←hC.2,Nat.pair_unpair]
  have hX : x=cfg x.unpair.1.unpair.1 0 (ret x.unpair.2.unpair.2) := by
    calc
      x=cfg x.unpair.1.unpair.1 x.unpair.1.unpair.2 x.unpair.2 := hx
      _=_ := congrArg₂ (cfg x.unpair.1.unpair.1) hC.1 hU
  calc
    step m x=step m (cfg x.unpair.1.unpair.1 0 (ret x.unpair.2.unpair.2)) := congrArg (step m) hX
    _=cfg x.unpair.1.unpair.1 0 (ret x.unpair.2.unpair.2) := step_return_terminal _ _ _
    _=x := hX.symm

end MachineStepEquations
end InvariantsUniversality.InvariantChoice.FiniteSlices.SnapshotRegister

end

open Function
open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
namespace InvariantsUniversality.InvariantChoice.FiniteSlices.SnapshotRegister
set_option linter.unusedSimpArgs false

def Reach (m a b : ℕ) : Prop := ∃ k,(step m)^[k] a=b

theorem Reach.stay (m a : ℕ) : Reach m a a := ⟨0,rfl⟩

theorem Reach.one {m a b : ℕ} (h : step m a=b) : Reach m a b :=
  ⟨1,by simpa using h⟩

theorem Reach.trans {m a b c : ℕ} (h : Reach m a b) (k : Reach m b c) : Reach m a c := by
  obtain ⟨i,hi⟩:=h
  obtain ⟨j,hj⟩:=k
  exact ⟨j+i,by rw [Function.iterate_add_apply,hi,hj]⟩

def exprCode : Expr→ℕ
  | .zero=>leaf 0
  | .succ=>leaf 1
  | .left=>leaf 2
  | .right=>leaf 3
  | .oracle=>leaf 4
  | .pair a b=>node 5 (exprCode a) (exprCode b)
  | .comp a b=>node 6 (exprCode a) (exprCode b)
  | .prim a b=>node 7 (exprCode a) (exprCode b)
  | .mu a=>muNode (exprCode a)

def pathCode : PhysicalDecoderPath→ℕ
  | []=>0
  | s::p=>push s.val (pathCode p)

def optionNatCode : Option ℕ→ℕ
  | none=>0
  | some n=>n+1

def optionBitCode (v : Option Bool) : ℕ := optionNatCode (v.map Bool.toNat)

theorem reachSearch
    (m g sd p k c i : ℕ) (oracleResult : ℕ→Option ℕ)
    (h : ∀ j stk, Reach m (cfg g stk (E sd p k c (Nat.pair i j)))
      (cfg g stk (ret (optionNatCode (oracleResult j))))) :
    ∀ j r stk, Reach m (cfg g stk (S sd p k c i j r))
      (cfg g stk (ret (optionNatCode (boundedSearch oracleResult r j)))) := by
  intro j r
  induction r generalizing j with
  | zero => intro stk; exact Reach.one (step_search_zero _ _ _ _ _ _ _ _ _)
  | succ r ih =>
    intro stk
    refine (Reach.one (step_search_succ m g stk sd p k c i j r)).trans ((h j _).trans ?_)
    cases he : oracleResult j with
    | none =>
      simp only [boundedSearch,he,optionNatCode]
      apply Reach.one
      simpa using step_search_resume m g stk sd p k c i j r 0
    | some a =>
      cases a with
      | zero =>
        simp only [boundedSearch,he,optionNatCode]
        apply Reach.one
        simpa using step_search_resume m g stk sd p k c i j r 1
      | succ a =>
        simp only [boundedSearch,he,optionNatCode]
        refine (Reach.one ?_).trans (ih (j+1) stk)
        simpa using step_search_resume m g stk sd p k c i j r (a+1+1)

/-- Exact arithmetic machine simulation for a fixed lineage whose
read requests have already been discharged. The stack is an
arbitrary parameter and is preserved until the answer is returned. -/
theorem reachEval_from_read (m g sd p : ℕ) (oracle : ℕ→Option ℕ)
    (h : ∀ i stk, Reach m (cfg g stk (R sd p i))
      (cfg g stk (ret (optionNatCode (oracle i))))) :
    ∀ k c i stk, Reach m (cfg g stk (E sd p k (exprCode c) i))
      (cfg g stk (ret (optionNatCode (evalFuelOnPartialOracle oracle k c i)))) := by
  intro k
  induction k with
  | zero =>
    intro c i stk
    exact Reach.one (step_eval_fuel_zero _ _ _ _ _ _ _)
  | succ k ih =>
    intro c i stk
    cases c with
    | zero => exact Reach.one (step_eval_leaf_zero _ _ _ _ _ _ _)
    | succ => exact Reach.one (step_eval_leaf_succ _ _ _ _ _ _ _)
    | left => exact Reach.one (step_eval_leaf_left _ _ _ _ _ _ _)
    | right => exact Reach.one (step_eval_leaf_right _ _ _ _ _ _ _)
    | oracle => exact (Reach.one (step_eval_leaf_read _ _ _ _ _ _ _)).trans (h i stk)
    | pair a b =>
      let K := push (job 1 [sd,p,k,exprCode b,i]) stk
      refine (Reach.one (step_eval_pair m g stk sd p k (exprCode a) (exprCode b) i)).trans
        ((ih a i K).trans ?_)
      cases ha : evalFuelOnPartialOracle oracle k a i with
      | none =>
        simp only [ha,evalFuelOnPartialOracle,Option.bind,optionNatCode]
        exact Reach.one (by simpa [K] using step_pair_left m g stk sd p k (exprCode b) i 0)
      | some u =>
        simp only [ha,evalFuelOnPartialOracle,Option.bind,optionNatCode]
        have hs : Reach m (cfg g K (ret (u+1)))
            (cfg g (push (job 2 [u+1]) stk) (E sd p k (exprCode b) i)) :=
          Reach.one (by simpa [K] using step_pair_left m g stk sd p k (exprCode b) i (u+1))
        refine hs.trans ((ih b i _).trans ?_)
        cases hb : evalFuelOnPartialOracle oracle k b i with
        | none =>
          simp only [hb,Option.bind,optionNatCode]
          exact Reach.one (by simpa using step_pair_right m g stk (u+1) 0)
        | some v =>
          simp only [hb,Option.bind,optionNatCode]
          exact Reach.one (by simpa using step_pair_right m g stk (u+1) (v+1))
    | comp a b =>
      let K := push (job 3 [sd,p,k,exprCode a]) stk
      refine (Reach.one (step_eval_comp m g stk sd p k (exprCode a) (exprCode b) i)).trans
        ((ih b i K).trans ?_)
      cases hb : evalFuelOnPartialOracle oracle k b i with
      | none =>
        simp only [hb,evalFuelOnPartialOracle,Option.bind,optionNatCode]
        exact Reach.one (by simpa [K] using step_comp_resume m g stk sd p k (exprCode a) 0)
      | some u =>
        simp only [hb,evalFuelOnPartialOracle,Option.bind,optionNatCode]
        have hs : Reach m (cfg g K (ret (u+1))) (cfg g stk (E sd p k (exprCode a) u)) :=
          Reach.one (by simpa [K] using step_comp_resume m g stk sd p k (exprCode a) (u+1))
        exact hs.trans (ih a u stk)
    | prim a b =>
      obtain ⟨⟨x,n⟩,rfl⟩ := Nat.pairEquiv.surjective i
      cases n with
      | zero =>
        simp only [evalFuelOnPartialOracle,Nat.pairEquiv_apply,Function.uncurry,Prod.fst,Prod.snd,Nat.unpair_pair]
        exact (Reach.one (step_eval_prim_zero m g stk sd p k (exprCode a) (exprCode b) x)).trans
          (ih a x stk)
      | succ n =>
        let K := push (job 4 [sd,p,k,exprCode b,x,n]) stk
        simp only [evalFuelOnPartialOracle,Nat.pairEquiv_apply,Function.uncurry,Prod.fst,Prod.snd,Nat.unpair_pair]
        simp only [exprCode]
        refine (Reach.one (step_eval_prim_succ m g stk sd p k (exprCode a) (exprCode b) x n)).trans
          ((ih (.prim a b) (Nat.pair x n) K).trans ?_)
        cases hb : evalFuelOnPartialOracle oracle k (.prim a b) (Nat.pair x n) with
        | none =>
          simp only [hb,Option.bind,optionNatCode]
          exact Reach.one (by simpa [K] using step_prim_resume m g stk sd p k (exprCode b) x n 0)
        | some u =>
          simp only [hb,Option.bind,optionNatCode]
          have hs : Reach m (cfg g K (ret (u+1)))
              (cfg g stk (E sd p k (exprCode b) (Nat.pair x (Nat.pair n u)))) :=
            Reach.one (by simpa [K] using step_prim_resume m g stk sd p k (exprCode b) x n (u+1))
          exact hs.trans (ih b _ _)
    | mu a =>
      refine (Reach.one (step_eval_mu m g stk sd p k (exprCode a) i)).trans ?_
      exact reachSearch m g sd p k (exprCode a) i
        (fun j=>evalFuelOnPartialOracle oracle k a (Nat.pair i j))
        (fun j stk=>ih a _ stk) 0 (k+1) stk

end InvariantsUniversality.InvariantChoice.FiniteSlices.SnapshotRegister

open Function
open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
namespace InvariantsUniversality.InvariantChoice.FiniteSlices.SnapshotRegister
set_option linter.unusedSimpArgs false

def snapshotRoot (K data sd : ℕ) : Baire :=
  fun i=>if sd=0 then (pairedRootPackRead K data i).unpair.1
      else (pairedRootPackRead K data i).unpair.2

theorem groundRead_eq_snapshot (K data sd i : ℕ) :
    groundRead K data sd i=optionNatCode (finiteReadAlong .zero (snapshotRoot K data sd) 0 K [] i) := by
  by_cases h : i<K <;> simp [groundRead,finiteReadAlong,optionNatCode,h,pairedRootPackRead,snapshotRoot]

theorem reachReadEval_packed (code : Expr) (n F K data : ℕ) :
    ∀ path : PhysicalDecoderPath,
      (∀ sd i stk, Reach (exprCode code)
        (cfg (inputCode n F K data) stk (R sd (pathCode path) i))
        (cfg (inputCode n F K data) stk
          (ret (optionNatCode (finiteReadAlong code (snapshotRoot K data sd) F K path i))))) ∧
      (∀ sd k expr i stk, Reach (exprCode code)
        (cfg (inputCode n F K data) stk (E sd (pathCode path) k (exprCode expr) i))
        (cfg (inputCode n F K data) stk
          (ret (optionNatCode (evalFuelOnPartialOracle (finiteReadAlong code
            (snapshotRoot K data sd) F K path) k expr i))))) := by
  intro path
  induction path with
  | nil =>
    have hR (sd i stk : ℕ) : Reach (exprCode code)
        (cfg (inputCode n F K data) stk (R sd 0 i))
        (cfg (inputCode n F K data) stk
          (ret (optionNatCode (finiteReadAlong code (snapshotRoot K data sd) F K [] i)))) := by
      apply Reach.one
      rw [step_read_base,groundRead_eq_snapshot]
      rfl
    exact ⟨hR,fun sd=>reachEval_from_read _ _ sd 0 _ (hR sd)⟩
  | cons s p ih =>
    have hR (sd i stk : ℕ) : Reach (exprCode code)
        (cfg (inputCode n F K data) stk (R sd (pathCode (s::p)) i))
        (cfg (inputCode n F K data) stk
          (ret (optionNatCode (finiteReadAlong code (snapshotRoot K data sd) F K (s::p) i)))) :=
      (Reach.one (step_read_extend _ _ _ _ _ _ sd i s (pathCode p))).trans
        (ih.2 sd F code (Nat.pair s.val i) stk)
    exact ⟨hR,fun sd=>reachEval_from_read _ _ sd (pathCode (s::p)) _ (hR sd)⟩

def extendSlotVote (v : Fin 64→Option Bool) (j : ℕ) : Option Bool :=
  if hj : j<64 then v ⟨j,hj⟩ else none

def voteCount (v : ℕ→Option Bool) (b : Bool) (k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun j=>v j=some b)).card

theorem voteCount_succ (v : ℕ→Option Bool) (b : Bool) (k : ℕ) :
    voteCount v b (k+1)=voteCount v b k+(if v k=some b then 1 else 0) := by
  unfold voteCount
  rw [Finset.range_add_one,Finset.filter_insert]
  by_cases h : v k=some b
  · have hn : k∉(Finset.range k).filter (fun j=>v j=some b) := by simp [Finset.mem_range]
    simp [h,Finset.card_insert_of_notMem hn]
  · simp [h]

theorem voteCount_extend64 (v : Fin 64→Option Bool) (b : Bool) :
    voteCount (extendSlotVote v) b 64=(visibleVotes v b).card := by
  let l : Fin 64↪ℕ := ⟨Fin.val,Fin.val_injective⟩
  have he : (visibleVotes v b).map l =
        (Finset.range 64).filter (fun j=>extendSlotVote v j=some b) := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt,by
        simpa [extendSlotVote,l] using (Finset.mem_filter.mp hi).2⟩
    · intro hj
      obtain ⟨hr,hm⟩:=Finset.mem_filter.mp hj
      have ht:=Finset.mem_range.mp hr
      exact Finset.mem_map.mpr ⟨⟨j,ht⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [extendSlotVote,ht] using hm⟩,rfl⟩
  unfold voteCount
  rw [←he,Finset.card_map]

def finishedVote (f t : ℕ) : ℕ := if t<33 then (if f<33 then 0 else 1) else 2

theorem finishedVote_extend64 (v : Fin 64→Option Bool) :
    finishedVote (voteCount (extendSlotVote v) false 64) (voteCount (extendSlotVote v) true 64)=
      optionBitCode (majorityVote v) := by
  unfold finishedVote majorityVote
  rw [voteCount_extend64,voteCount_extend64]
  by_cases hT : 33≤(visibleVotes v true).card
  · simp [hT,not_lt_of_ge hT,optionBitCode,optionNatCode]
  · by_cases hF : 33≤(visibleVotes v false).card
    · simp [hT,hF,lt_of_not_ge hT,not_lt_of_ge hF,optionBitCode,optionNatCode]
    · simp [hT,hF,lt_of_not_ge hT,lt_of_not_ge hF,optionBitCode,optionNatCode]

theorem reachVote {m g n p : ℕ} (v : ℕ→Option Bool)
    (hv : ∀ j, j<64→∀ stk, Reach m (cfg g stk (D n (push j p)))
      (cfg g stk (ret (optionBitCode (v j))))) :
    ∀ k, k≤64→∀ f t stk, Reach m (cfg g stk (V n p k f t))
      (cfg g stk (ret (finishedVote (f+voteCount v false k) (t+voteCount v true k)))) := by
  intro k
  induction k with
  | zero =>
    intro hk f t stk
    apply Reach.one
    simpa [finishedVote,voteCount] using step_vote_zero m g stk n p f t
  | succ k ih =>
    intro hk f t stk
    refine (Reach.one (step_vote_succ m g stk n p k f t)).trans
      ((hv k (by omega) _).trans ((Reach.one (step_vote_resume m g stk n p k f t _)).trans ?_))
    let f' := if optionBitCode (v k)=1 then f+1 else f
    let t' := if optionBitCode (v k)=2 then t+1 else t
    have hf : f'+voteCount v false k=f+voteCount v false (k+1) := by
      rw [voteCount_succ]
      cases hvk : v k with
      | none => simp [f',hvk,optionBitCode,optionNatCode]
      | some b => cases b <;> simp [f',hvk,optionBitCode,optionNatCode]; omega
    have ht : t'+voteCount v true k=t+voteCount v true (k+1) := by
      rw [voteCount_succ]
      cases hvk : v k with
      | none => simp [t',hvk,optionBitCode,optionNatCode]
      | some b => cases b <;> simp [t',hvk,optionBitCode,optionNatCode]; omega
    simpa only [hf,ht] using ih (by omega) f' t' stk

end InvariantsUniversality.InvariantChoice.FiniteSlices.SnapshotRegister

open Function
open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
namespace InvariantsUniversality.InvariantChoice.FiniteSlices.SnapshotRegister
set_option linter.unusedSimpArgs false

theorem binaryOracle_numeric (x : Option ℕ) (b : Bool) :
    binaryOracleAnswer x=some b ↔ optionNatCode x=b.toNat+1 := by
  cases x with
  | none => cases b <;> simp [binaryOracleAnswer,optionNatCode]
  | some n =>
    cases n with
    | zero => cases b <;> simp [binaryOracleAnswer,optionNatCode]
    | succ n =>
      cases n with
      | zero => cases b <;> simp [binaryOracleAnswer,optionNatCode]
      | succ n => cases b <;> simp [binaryOracleAnswer,optionNatCode]

theorem binaryOracle_numeric_none (x : Option ℕ) (h : binaryOracleAnswer x=none) :
    ¬(optionNatCode x=1∨optionNatCode x=2) := by
  rintro (h₀|h₁)
  · have hb := (binaryOracle_numeric x false).mpr h₀
    rw [h] at hb
    contradiction
  · have hb := (binaryOracle_numeric x true).mpr h₁
    rw [h] at hb
    contradiction

set_option maxHeartbeats 500000 in
theorem reachDecode_packed (code : Expr) (n F K data : ℕ) :
    ∀ depth path stk, Reach (exprCode code)
      (cfg (inputCode n F K data) stk (D depth (pathCode path)))
      (cfg (inputCode n F K data) stk (ret (optionBitCode
        (finiteTwoRecordDecodeAlong code (snapshotRoot K data 0)
          (snapshotRoot K data 1) F K depth path)))) := by
  intro depth
  induction depth with
  | zero =>
    intro path stk
    let m := exprCode code
    let g := inputCode n F K data
    let p := pathCode path
    let r₀ := finiteReadAlong code (snapshotRoot K data 0) F K path 0
    let r₁ := finiteReadAlong code (snapshotRoot K data 1) F K path 0
    refine (Reach.one (step_decode_zero m g stk p)).trans
      (((reachReadEval_packed code n F K data path).1 0 0 _).trans ?_)
    change Reach m (cfg g (push (job 6 [p]) stk) (ret (optionNatCode r₀)))
      (cfg g stk (ret (optionBitCode ((binaryOracleAnswer r₀).bind fun a=>
        (binaryOracleAnswer r₁).bind fun b=>some (Bool.xor a b)))))
    cases ha : binaryOracleAnswer r₀ with
    | none =>
      have h' := step_leaf_left m g stk p (optionNatCode r₀)
      rw [ite_eq_right (binaryOracle_numeric_none r₀ ha)] at h'
      simpa [ha,Option.bind,optionBitCode,optionNatCode] using Reach.one h'
    | some a =>
      have ha' := (binaryOracle_numeric r₀ a).mp ha
      have ha'' : optionNatCode r₀=1∨optionNatCode r₀=2 := by cases a <;> simp [ha']
      have hL := step_leaf_left m g stk p (optionNatCode r₀)
      rw [ite_eq_left ha''] at hL
      refine (Reach.one hL).trans (((reachReadEval_packed code n F K data path).1 1 0 _).trans ?_)
      change Reach m (cfg g (push (job 7 [optionNatCode r₀]) stk) (ret (optionNatCode r₁))) _
      cases hb : binaryOracleAnswer r₁ with
      | none =>
        have h' := step_leaf_right m g stk (optionNatCode r₀) (optionNatCode r₁)
        rw [ite_eq_right (binaryOracle_numeric_none r₁ hb)] at h'
        simpa [ha,hb,Option.bind,optionBitCode,optionNatCode] using Reach.one h'
      | some b =>
        have hb' := (binaryOracle_numeric r₁ b).mp hb
        have hb'' : optionNatCode r₁=1∨optionNatCode r₁=2 := by cases b <;> simp [hb']
        have hR := step_leaf_right m g stk (optionNatCode r₀) (optionNatCode r₁)
        rw [ite_eq_left hb'',ha',hb'] at hR
        have hCode : optionBitCode (some (Bool.xor a b)) =
            (if b.toNat+1=a.toNat+1 then 1 else 2) := by cases a <;> cases b <;> rfl
        simp only [ha,hb,Option.bind,ha',hb',hCode]
        exact Reach.one hR
  | succ depth ih =>
    intro path stk
    let m := exprCode code
    let g := inputCode n F K data
    let p := pathCode path
    let v (s : Fin 64) :=
      finiteTwoRecordDecodeAlong code (snapshotRoot K data 0) (snapshotRoot K data 1) F K depth (s::path)
    have hv (j : ℕ) (hj : j<64) (stk : ℕ) :
        Reach m (cfg g stk (D depth (push j p)))
        (cfg g stk (ret (optionBitCode (extendSlotVote v j)))) := by
      simpa [extendSlotVote,hj,v,p,pathCode] using ih (⟨j,hj⟩::path) stk
    refine (Reach.one (step_decode_succ m g stk depth p)).trans ?_
    change Reach m (cfg g stk (V depth p 64 0 0)) (cfg g stk (ret (optionBitCode (majorityVote v))))
    simpa only [Nat.zero_add,finishedVote_extend64] using reachVote (m:=m) (g:=g) (n:=depth)
      (p:=p) (extendSlotVote v) hv 64 le_rfl 0 0 stk

theorem pureSnapshotResult_inputCode (code : Expr) (n F K data : ℕ) :
    pureSnapshotResult code (inputCode n F K data)=
      finiteTwoRecordDecodeAlong code (snapshotRoot K data 0) (snapshotRoot K data 1) F K n [] := by
  rw [show snapshotRoot K data 0 = (fun i=>(pairedRootPackRead K data i).unpair.1) from rfl,
    show snapshotRoot K data 1 = (fun i=>(pairedRootPackRead K data i).unpair.2) from rfl]
  simp [pureSnapshotResult,inputCode,packedSnapshotDecode]

theorem machineResult_hits_pure (code : Expr) (input : ℕ) :
    optionBitCode (pureSnapshotResult code input)∈
      finiteRegisterResult initialTerm.val (step (exprCode code)) statusTerm.val outputTerm.val input := by
  rcases Nat.pairEquiv.surjective input with ⟨⟨a,data⟩,rfl⟩
  rcases Nat.pairEquiv.surjective a with ⟨⟨n,l⟩,rfl⟩
  rcases Nat.pairEquiv.surjective l with ⟨⟨F,K⟩,rfl⟩
  let input := inputCode n F K data
  let c := optionBitCode (pureSnapshotResult code input)
  change c∈finiteRegisterResult initialTerm.val (step (exprCode code)) statusTerm.val outputTerm.val input
  have hr : Reach (exprCode code) (initialTerm.val input) (cfg input 0 (ret c)) := by
    simpa only [input,c,pureSnapshotResult_inputCode,initialTerm_exact,pathCode] using
      reachDecode_packed code n F K data n [] 0
  obtain ⟨k,hk⟩:=hr
  apply (finiteRegisterResult_exact (terminal_freezes (exprCode code)) _ _).mpr
  refine ⟨k,?_⟩
  rw [hk,outputTerm_exact,statusTerm_exact]
  exact ⟨⟨rfl,by simp [ret]⟩,rfl⟩

theorem pureSnapshotResult_code_recursive (code : Expr) :
    ActualTotalRecursiveIn ∅ (fun input=>optionBitCode (pureSnapshotResult code input)) :=
  nativeRecursiveIn_pointwise_eq (machineResult_recursive (exprCode code))
    (fun n=>Part.eq_some_iff.mpr (machineResult_hits_pure code n))

theorem pureSnapshotStatus_recursive (code : Expr) :
    ActualTotalRecursiveIn ∅ (pureSnapshotStatus code) := by
  apply nativeRecursiveIn_pointwise_eq (ActualTotalRecursiveIn.branchZero
    (pureSnapshotResult_code_recursive code) (ActualTotalRecursiveIn.const 1) ActualTotalRecursiveIn.zero)
  intro n
  cases h : pureSnapshotResult code n <;> simp [pureSnapshotStatus,h,optionBitCode,optionNatCode]

theorem pureSnapshotOutput_recursive (code : Expr) :
    ActualTotalRecursiveIn ∅ (pureSnapshotOutput code) := by
  apply nativeRecursiveIn_pointwise_eq (ActualTotalRecursiveIn.branchEqConst 2
    (pureSnapshotResult_code_recursive code) (ActualTotalRecursiveIn.const 1) ActualTotalRecursiveIn.zero)
  intro n
  cases h : pureSnapshotResult code n with
  | none => simp [pureSnapshotOutput,h,optionBitCode,optionNatCode]
  | some b => cases b <;> simp [pureSnapshotOutput,h,optionBitCode,optionNatCode]

end InvariantsUniversality.InvariantChoice.FiniteSlices.SnapshotRegister

open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

/-- The checked operational two-record decoder is a genuine
Turing computation in exactly its original two input records. -/
theorem twoRecordDecoder_recursiveIn_actual (code : Expr) (p q : Baire) :
    Nat.RecursiveIn (rootPairOracleBank p q) (fun n=>(twoRecordPartialDecode code p q n).map Bool.toNat) :=
  twoRecordDecoder_recursiveIn_of_ordinary_snapshot code p q
    (SnapshotRegister.pureSnapshotStatus_recursive code) (SnapshotRegister.pureSnapshotOutput_recursive code)

end InvariantsUniversality.InvariantChoice.FiniteSlices
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Part
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

private theorem decodedPair_subst {O Q : Set (ℕ→.ℕ)} {f : ℕ→.ℕ}
    (h : Nat.RecursiveIn O f) (hq : ∀ g∈O,Nat.RecursiveIn Q g) :
    Nat.RecursiveIn Q f := by
  induction h with
  | zero => exact .zero
  | succ => exact .succ
  | left => exact .left
  | right => exact .right
  | oracle g hg => exact hq g hg
  | pair _ _ ihf ihg => exact .pair ihf ihg
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | prec _ _ ihf ihg => exact .prec ihf ihg
  | rfind _ ih => exact .rfind ih
theorem twoRecordTarget_computable_from_one_actual_oracle
    (code : Expr) (p q : Baire) (target : Cantor) (O : Set (ℕ→.ℕ))
    (hp : ActualTotalRecursiveIn O p) (hq : ActualTotalRecursiveIn O q)
    (h : ∀ n,CertifiedTwoRecordBit code n p q (target n)) :
    ActualTotalRecursiveIn O (fun n=>(target n).toNat) := by
  have hDecoder := decodedPair_subst (Q:=O)
    (twoRecordDecoder_recursiveIn_actual code p q) (fun g hg=>by
      rcases (show g=(fun i=>Part.some (p i)) ∨ g=(fun i=>Part.some (q i)) from hg) with e|e
      · exact e.symm ▸ hp
      · exact e.symm ▸ hq)
  have he : (fun n=>(twoRecordPartialDecode code p q n).map Bool.toNat)=
      (fun n=>Part.some ((target n).toNat)) := by
    funext n
    apply Part.eq_some_iff.mpr
    rw [Part.mem_map_iff]
    exact ⟨target n,twoRecordPartialDecode_correct code p q n (target n) (h n),rfl⟩
  rw [he] at hDecoder
  exact hDecoder

end InvariantsUniversality.InvariantChoice.FiniteSlices
#print axioms InvariantsUniversality.InvariantChoice.FiniteSlices.twoRecordTarget_computable_from_one_actual_oracle
