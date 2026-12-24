import PrintedRawUltrafilterFlip845
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import PrintedLocalSelectionFull821
import PrintedRawMissingFairSplit841
import Mathlib.MeasureTheory.Measure.Prod
import PrintedClassHitTestIncidence843
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Probability.ProductMeasure
import Mathlib.Data.Part
import Mathlib.Data.Nat.PSub

section
open Part
def PFun (α β : Type*) :=
  α → Part β

/-- `α →. β` is notation for the type `PFun α β` of partial functions from `α` to `β`. -/
infixr:25 " →. " => PFun


namespace PFun
variable {α β : Type*}
@[coe]
protected def lift (f : α → β) : α →. β := fun a => Part.some (f a)
instance coe : Coe (α → β) (α →. β) := ⟨PFun.lift⟩
end PFun

namespace Nat

section Rfind

variable (p : ℕ →. Bool)

private def lbp (m n : ℕ) : Prop :=
  m = n + 1 ∧ ∀ k ≤ n, false ∈ p k

private theorem wf_lbp (H : ∃ n, true ∈ p n ∧ ∀ k < n, (p k).Dom) : WellFounded (lbp p) :=
  ⟨by
    let ⟨n, pn⟩ := H
    suffices ∀ m k, n ≤ k + m → Acc (lbp p) k by exact fun a => this _ _ (Nat.le_add_left _ _)
    intro m k kn
    induction m generalizing k with (refine ⟨_, fun y r => ?_⟩; rcases r with ⟨rfl, a⟩)
    | zero => injection mem_unique pn.1 (a _ kn)
    | succ m IH => exact IH _ (by rw [Nat.add_right_comm]; exact kn)⟩

variable (H : ∃ n, true ∈ p n ∧ ∀ k < n, (p k).Dom)

/-- Find the smallest `n` satisfying `p n`, where all `p k` for `k < n` are defined as false.
Returns a subtype. -/
def rfindX : { n // true ∈ p n ∧ ∀ m < n, false ∈ p m } :=
  suffices ∀ k, (∀ n < k, false ∈ p n) → { n // true ∈ p n ∧ ∀ m < n, false ∈ p m } from
    this 0 fun _ => (Nat.not_lt_zero _).elim
  @WellFounded.fix _ _ (lbp p) (wf_lbp p H)
    (by
      intro m IH al
      have pm : (p m).Dom := by
        rcases H with ⟨n, h₁, h₂⟩
        rcases lt_trichotomy m n with (h₃ | h₃ | h₃)
        · exact h₂ _ h₃
        · rw [h₃]
          exact h₁.fst
        · injection mem_unique h₁ (al _ h₃)
      cases e : (p m).get pm
      · suffices ∀ᵉ k ≤ m, false ∈ p k from IH _ ⟨rfl, this⟩ fun n h => this _ (le_of_lt_succ h)
        intro n h
        rcases h.lt_or_eq_dec with h | h
        · exact al _ h
        · rw [h]
          exact ⟨_, e⟩
      · exact ⟨m, ⟨_, e⟩, al⟩)

end Rfind

/-- Find the smallest `n` satisfying `p n`, where all `p k` for `k < n` are defined as false.
Returns a `Part`. -/
def rfind (p : ℕ →. Bool) : Part ℕ :=
  ⟨_, fun h => (rfindX p h).1⟩

theorem rfind_spec {p : ℕ →. Bool} {n : ℕ} (h : n ∈ rfind p) : true ∈ p n :=
  h.snd ▸ (rfindX p h.fst).2.1

theorem rfind_min {p : ℕ →. Bool} {n : ℕ} (h : n ∈ rfind p) : ∀ {m : ℕ}, m < n → false ∈ p m :=
  @(h.snd ▸ @((rfindX p h.fst).2.2))

@[simp]
theorem rfind_dom {p : ℕ →. Bool} :
    (rfind p).Dom ↔ ∃ n, true ∈ p n ∧ ∀ {m : ℕ}, m < n → (p m).Dom :=
  Iff.rfl

theorem rfind_dom' {p : ℕ →. Bool} :
    (rfind p).Dom ↔ ∃ n, true ∈ p n ∧ ∀ {m : ℕ}, m ≤ n → (p m).Dom :=
  exists_congr fun _ =>
    and_congr_right fun pn =>
      ⟨fun H _ h => (Decidable.eq_or_lt_of_le h).elim (fun e => e.symm ▸ pn.fst) (H _), fun H _ h =>
        H (le_of_lt h)⟩

@[simp]
theorem mem_rfind {p : ℕ →. Bool} {n : ℕ} :
    n ∈ rfind p ↔ true ∈ p n ∧ ∀ {m : ℕ}, m < n → false ∈ p m :=
  ⟨fun h => ⟨rfind_spec h, @rfind_min _ _ h⟩, fun ⟨h₁, h₂⟩ => by
    let ⟨m, hm⟩ := dom_iff_mem.1 <| (@rfind_dom p).2 ⟨_, h₁, fun {m} mn => (h₂ mn).fst⟩
    rcases lt_trichotomy m n with (h | h | h)
    · injection mem_unique (h₂ h) (rfind_spec hm)
    · rwa [← h]
    · injection mem_unique h₁ (rfind_min hm h)⟩

end Nat

namespace Nat

/--
The type of partial functions recursive in a set of oracles `O` is the smallest type containing
the constant zero, the successor, left and right projections, each oracle `g ∈ O`,
and is closed under pairing, composition, primitive recursion, and μ-recursion.
-/
protected inductive RecursiveIn (O : Set (ℕ →. ℕ)) : (ℕ →. ℕ) → Prop
  | zero : Nat.RecursiveIn O fun _ => 0
  | succ : Nat.RecursiveIn O Nat.succ
  | left : Nat.RecursiveIn O fun n => (Nat.unpair n).1
  | right : Nat.RecursiveIn O fun n => (Nat.unpair n).2
  | oracle : ∀ g ∈ O, Nat.RecursiveIn O g
  | pair {f h : ℕ →. ℕ} (hf : Nat.RecursiveIn O f) (hh : Nat.RecursiveIn O h) :
      Nat.RecursiveIn O fun n => (Nat.pair <$> f n <*> h n)
  | comp {f h : ℕ →. ℕ} (hf : Nat.RecursiveIn O f) (hh : Nat.RecursiveIn O h) :
      Nat.RecursiveIn O fun n => h n >>= f
  | prec {f h : ℕ →. ℕ} (hf : Nat.RecursiveIn O f) (hh : Nat.RecursiveIn O h) :
      Nat.RecursiveIn O fun p =>
        let (a, n) := Nat.unpair p
        n.rec (f a) fun y IH => do
          let i ← IH
          h (Nat.pair a (Nat.pair y i))
  | rfind {f : ℕ →. ℕ} (hf : Nat.RecursiveIn O f) :
      Nat.RecursiveIn O fun a =>
        Nat.rfind fun n => (fun m => m = 0) <$> f (Nat.pair a n)

end Nat

end

open Part
namespace InvariantsUniversality.InvariantChoice.FiniteSlices


private theorem recursiveIn_pointwise_eq {O : Set (ℕ →. ℕ)} {f g : ℕ→.ℕ}
    (h : Nat.RecursiveIn O f) (he : ∀ n, f n=g n) : Nat.RecursiveIn O g :=
  (funext he : f=g) ▸ h

private theorem recursiveIn_id {O : Set (ℕ →. ℕ)} :
    Nat.RecursiveIn O (fun n=>Part.some n) := by
  apply recursiveIn_pointwise_eq (Nat.RecursiveIn.pair (O:=O) Nat.RecursiveIn.left Nat.RecursiveIn.right)
  intro n
  simp [Seq.seq,Functor.map,Nat.pair_unpair]

/-- Compiles an actual numerical clock register of the form
`n ↦ (input,time)`, whose infinite repetitions are never certified
by a totality test. -/
theorem recursiveIn_iterated_step {O : Set (ℕ →. ℕ)} {step : ℕ→ℕ}
    (hstep : Nat.RecursiveIn O (fun n=>Part.some (step n))) :
    Nat.RecursiveIn O (fun n=>Part.some ((step^[n.unpair.2]) n.unpair.1)) := by
  let h : ℕ→.ℕ := fun n=>Part.some (step n.unpair.2.unpair.2)
  have hr : Nat.RecursiveIn O h := by
    exact recursiveIn_pointwise_eq
      (Nat.RecursiveIn.comp hstep (Nat.RecursiveIn.comp Nat.RecursiveIn.right Nat.RecursiveIn.right)) (fun n=>by simp [h,Bind.bind,Part.bind_some])
  have he (a n : ℕ) :
      Nat.rec (motive:=fun _=>Part ℕ) (Part.some a)
        (fun y IH=>IH.bind (fun i=>h (Nat.pair a (Nat.pair y i)))) n =
        Part.some ((step^[n]) a) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (Nat.rec (motive:=fun _=>Part ℕ) (Part.some a)
        (fun y IH=>IH.bind (fun i=>h (Nat.pair a (Nat.pair y i)))) n).bind
        (fun i=>h (Nat.pair a (Nat.pair n i))) = _
      rw [ih]
      simp [h,Function.iterate_succ_apply']
  apply recursiveIn_pointwise_eq (Nat.RecursiveIn.prec recursiveIn_id hr)
  intro p
  rcases p.unpair with ⟨a,n⟩
  exact he a n

end InvariantsUniversality.InvariantChoice.FiniteSlices

open Part
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

abbrev ActualTotalRecursiveIn (O : Set (ℕ→.ℕ)) (f : ℕ→ℕ) : Prop :=
  Nat.RecursiveIn O (fun n=>Part.some (f n))

namespace ActualTotalRecursiveIn

variable {O : Set (ℕ→.ℕ)}

theorem id : ActualTotalRecursiveIn O (fun n=>n) := recursiveIn_id
theorem left : ActualTotalRecursiveIn O (fun a=>a.unpair.1) := Nat.RecursiveIn.left
theorem right : ActualTotalRecursiveIn O (fun a=>a.unpair.2) := Nat.RecursiveIn.right
theorem zero : ActualTotalRecursiveIn O (fun _=>0) := Nat.RecursiveIn.zero
theorem succ : ActualTotalRecursiveIn O Nat.succ := Nat.RecursiveIn.succ

theorem comp {f g : ℕ→ℕ} (hf : ActualTotalRecursiveIn O f) (hg : ActualTotalRecursiveIn O g) :
    ActualTotalRecursiveIn O (f ∘ g) :=
  recursiveIn_pointwise_eq (Nat.RecursiveIn.comp hf hg) (fun x=>by simp [Bind.bind])

theorem pair {f g : ℕ→ℕ} (hf : ActualTotalRecursiveIn O f) (hg : ActualTotalRecursiveIn O g) :
    ActualTotalRecursiveIn O (fun n=>Nat.pair (f n) (g n)) :=
  recursiveIn_pointwise_eq (Nat.RecursiveIn.pair hf hg) (fun x=>by simp [Seq.seq,Functor.map])

theorem const (a : ℕ) : ActualTotalRecursiveIn O (fun _=>a) := by
  induction a with
  | zero => exact zero
  | succ a ih =>
    change ActualTotalRecursiveIn O (Nat.succ ∘ (fun _ : ℕ=>a))
    exact comp succ ih

theorem pred : ActualTotalRecursiveIn O Nat.pred := by
  have hJ : ActualTotalRecursiveIn O (fun n=>Nat.pair 0 n) := pair zero id
  have hStep : ActualTotalRecursiveIn O (fun n=>n.unpair.2.unpair.1) := comp left right
  apply recursiveIn_pointwise_eq (Nat.RecursiveIn.comp (Nat.RecursiveIn.prec zero hStep) hJ)
  intro n
  have he (a n : ℕ) :
      Nat.rec (motive:=fun _=>Part ℕ) (Part.some 0)
        (fun y IH=>IH.bind (fun i=>Part.some (Nat.pair a (Nat.pair y i)).unpair.2.unpair.1)) n =
      Part.some n.pred := by
    cases n with
    | zero => rfl
    | succ n =>
      change (Nat.rec (motive:=fun _=>Part ℕ) (Part.some 0)
        (fun y IH=>IH.bind (fun i=>Part.some (Nat.pair a (Nat.pair y i)).unpair.2.unpair.1)) n).bind
        (fun i=>Part.some (Nat.pair a (Nat.pair n i)).unpair.2.unpair.1) = _
      have hd (n : ℕ) : (Nat.rec (motive:=fun _=>Part ℕ) (Part.some 0)
          (fun y IH=>IH.bind (fun i=>Part.some (Nat.pair a (Nat.pair y i)).unpair.2.unpair.1)) n).Dom := by
        induction n with
        | zero => trivial
        | succ n ih => exact ⟨ih,trivial⟩
      have h : (Nat.rec (motive:=fun _=>Part ℕ) (Part.some 0)
        (fun y IH=>IH.bind (fun i=>Part.some (Nat.pair a (Nat.pair y i)).unpair.2.unpair.1)) n).bind
          (fun _=>Part.some n) = Part.some n := by
        apply Part.eq_some_iff.mpr
        obtain ⟨i,hi⟩ := Part.dom_iff_mem.mp (hd n)
        exact Part.mem_bind_iff.mpr ⟨i,hi,Part.mem_some _⟩
      simpa only [Nat.unpair_pair,Nat.pred_succ] using h
  simpa [Bind.bind] using he 0 n

theorem sub : ActualTotalRecursiveIn O (fun a=>a.unpair.1-a.unpair.2) := by
  apply recursiveIn_pointwise_eq (recursiveIn_iterated_step pred)
  intro a
  have he (first second : ℕ) : (Nat.pred^[second]) first=first-second := by
    induction second with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih]
      change (first-n)-1=first-(n+1)
      omega
  exact congrArg Part.some (he a.unpair.1 a.unpair.2)

end ActualTotalRecursiveIn
end InvariantsUniversality.InvariantChoice.FiniteSlices

open Part
namespace InvariantsUniversality.InvariantChoice.FiniteSlices.ActualTotalRecursiveIn

variable {O : Set (ℕ→.ℕ)}

/-- Total arithmetic branch, choosing the first of two numeric
registers iff the independent test register is zero. -/
theorem chooseZero : ActualTotalRecursiveIn O
    (fun n=>if n.unpair.2=0 then n.unpair.1.unpair.1 else n.unpair.1.unpair.2) := by
  have hStep : ActualTotalRecursiveIn O (fun n=>n.unpair.1.unpair.2) := comp right left
  have hPrec := Nat.RecursiveIn.prec (show ActualTotalRecursiveIn O _ from left) hStep
  have he (a n : ℕ) :
      Nat.rec (motive:=fun _=>Part ℕ) (Part.some a.unpair.1)
          (fun _ IH=>IH.bind (fun _=>Part.some a.unpair.2)) n =
        Part.some (if n=0 then a.unpair.1 else a.unpair.2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      change (Nat.rec (motive:=fun _=>Part ℕ) (Part.some a.unpair.1)
          (fun _ IH=>IH.bind (fun _=>Part.some a.unpair.2)) n).bind
          (fun _=>Part.some a.unpair.2) = _
      simp [ih]
  apply recursiveIn_pointwise_eq hPrec
  intro z
  cases hz : z.unpair with
  | mk a n =>
    simp only [hz]
    simpa only [Bind.bind,Nat.unpair_pair] using he a n

theorem branchZero {test f g : ℕ→ℕ} (ht : ActualTotalRecursiveIn O test)
    (hf : ActualTotalRecursiveIn O f) (hg : ActualTotalRecursiveIn O g) :
    ActualTotalRecursiveIn O (fun n=>if test n=0 then f n else g n) := by
  apply recursiveIn_pointwise_eq (comp chooseZero (pair (pair hf hg) ht))
  intro n
  simp

theorem lessThan {f g : ℕ→ℕ} (hf : ActualTotalRecursiveIn O f) (hg : ActualTotalRecursiveIn O g) :
    ActualTotalRecursiveIn O (fun n=>if f n<g n then 1 else 0) := by
  have hsub : ActualTotalRecursiveIn O (fun n=>g n-f n) := by
    apply recursiveIn_pointwise_eq (comp sub (pair hg hf))
    intro n
    simp
  apply recursiveIn_pointwise_eq (branchZero hsub zero (const 1))
  intro n
  by_cases h : f n<g n
  · have hne : g n-f n≠0 := by omega
    simp [h,hne]
  · have he : g n-f n=0 := by omega
    simp [h,he]

end InvariantsUniversality.InvariantChoice.FiniteSlices.ActualTotalRecursiveIn

open Part
namespace InvariantsUniversality.InvariantChoice.FiniteSlices.ActualTotalRecursiveIn

variable {O : Set (ℕ→.ℕ)}

def constDivModStep (base x : ℕ) : ℕ :=
  let (q,r) := x.unpair
  if r+1<base then Nat.pair q (r+1) else Nat.pair (q+1) 0

theorem constDivModStep_recursive (base : ℕ) :
    ActualTotalRecursiveIn O (constDivModStep base) := by
  have hSuccL : ActualTotalRecursiveIn O (fun n=>n.unpair.1+1) := comp succ left
  have hSuccR : ActualTotalRecursiveIn O (fun n=>n.unpair.2+1) := comp succ right
  apply recursiveIn_pointwise_eq
    (branchZero (lessThan hSuccR (const base)) (pair hSuccL zero) (pair left hSuccR))
  intro x
  cases h : x.unpair with
  | mk q r =>
    by_cases hh : r+1<base
    · simp [constDivModStep,h,hh]
    · simp [constDivModStep,h,hh]

theorem constDivModStep_exact {base : ℕ} (hb : 0<base) (n : ℕ) :
    ((constDivModStep base)^[n]) (Nat.pair 0 0)=Nat.pair (n/base) (n%base) := by
  induction n with
  | zero => simp [Function.iterate_zero_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    have h := Nat.mod_add_div n base
    have hr := Nat.mod_lt n hb
    have he : n+1=(n%base+1)+base*(n/base) := by omega
    by_cases ht : n%base+1<base
    · have hm : (n+1)%base=n%base+1 := by
        rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]
      have hq : (n+1)/base=n/base := by
        rw [he,Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt ht,Nat.zero_add]
      simp [constDivModStep,ht,hm,hq]
    · have hh : n%base+1=base := by omega
      have hN : n+1=0+base*(n/base+1) := by
        rw [he,hh,Nat.mul_add,Nat.mul_one,Nat.zero_add,Nat.add_comm]
      have hm : (n+1)%base=0 := by rw [hN,Nat.add_mul_mod_self_left,Nat.zero_mod]
      have hq : (n+1)/base=n/base+1 := by rw [hN,Nat.add_mul_div_left _ _ hb,Nat.zero_div,Nat.zero_add]
      simp [constDivModStep,ht,hm,hq]

theorem constDivMod {base : ℕ} (h : 0<base) :
    ActualTotalRecursiveIn O (fun n=>Nat.pair (n/base) (n%base)) := by
  apply recursiveIn_pointwise_eq (comp (recursiveIn_iterated_step (constDivModStep_recursive base))
    (pair (const (Nat.pair 0 0)) id))
  intro n
  simp only [Function.comp_def,Nat.unpair_pair]
  exact congrArg Part.some (constDivModStep_exact h n)

theorem divideConst {base : ℕ} (h : 0<base) :
    ActualTotalRecursiveIn O (fun n=>n/base) := by
  apply recursiveIn_pointwise_eq (comp left (constDivMod h))
  intro n
  simp

theorem modConst {base : ℕ} (h : 0<base) :
    ActualTotalRecursiveIn O (fun n=>n%base) := by
  apply recursiveIn_pointwise_eq (comp right (constDivMod h))
  intro n
  simp

end InvariantsUniversality.InvariantChoice.FiniteSlices.ActualTotalRecursiveIn

open Part
namespace InvariantsUniversality.InvariantChoice.FiniteSlices.ActualTotalRecursiveIn
variable {O : Set (ℕ→.ℕ)}

theorem add : ActualTotalRecursiveIn O (fun n=>n.unpair.1+n.unpair.2) := by
  apply recursiveIn_pointwise_eq (recursiveIn_iterated_step succ)
  intro n
  have hh (a k : ℕ) : (Nat.succ^[k]) a=a+k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih]; rfl
  exact congrArg Part.some (hh _ _)

theorem sum {f g : ℕ→ℕ} (hf : ActualTotalRecursiveIn O f) (hg : ActualTotalRecursiveIn O g) :
    ActualTotalRecursiveIn O (fun n=>f n+g n) := by
  apply recursiveIn_pointwise_eq (comp add (pair hf hg))
  intro n
  simp

theorem diff {f g : ℕ→ℕ} (hf : ActualTotalRecursiveIn O f) (hg : ActualTotalRecursiveIn O g) :
    ActualTotalRecursiveIn O (fun n=>f n-g n) := by
  apply recursiveIn_pointwise_eq (comp sub (pair hf hg))
  intro n
  simp

theorem mulConst (a : ℕ) : ActualTotalRecursiveIn O (fun n=>a*n) := by
  have ht := sum (const (O:=O) a) id
  apply recursiveIn_pointwise_eq (comp (recursiveIn_iterated_step ht) (pair zero id))
  intro n
  have hh (k : ℕ) : ((fun n=>a+n)^[k]) 0=a*k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih,Nat.mul_succ,Nat.add_comm]
  simp only [Function.comp_def,Nat.unpair_pair]
  exact congrArg Part.some (hh _)

theorem branchEqConst {test f g : ℕ→ℕ} (a : ℕ) (ht : ActualTotalRecursiveIn O test)
    (hf : ActualTotalRecursiveIn O f) (hg : ActualTotalRecursiveIn O g) :
    ActualTotalRecursiveIn O (fun n=>if test n=a then f n else g n) := by
  apply recursiveIn_pointwise_eq
    (branchZero (sum (diff ht (const a)) (diff (const a) ht)) hf hg)
  intro n
  by_cases h : test n=a
  · simp [h]
  · have hh : test n-a+(a-test n)≠0 := by omega
    change Part.some (if test n-a+(a-test n)=0 then f n else g n)=
      Part.some (if test n=a then f n else g n)
    rw [ite_eq_right hh,ite_eq_right h]

end InvariantsUniversality.InvariantChoice.FiniteSlices.ActualTotalRecursiveIn

namespace InvariantsUniversality.InvariantChoice.FiniteSlices
open Set Part
open InvariantsUniversality.JPCube (Cantor)
def physicalTapeOracle (x : Cantor) : ℕ→.ℕ := fun i=>Part.some (x i).toNat

def physicalTapeReducesTo (x y : Cantor) : Prop :=
  Nat.RecursiveIn ({physicalTapeOracle y} : Set (ℕ→.ℕ)) (physicalTapeOracle x)

private theorem physicalRecursiveIn_subst {O Q : Set (ℕ→.ℕ)} {f : ℕ→.ℕ}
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

theorem physicalTapeReducesTo_trans {x y z : Cantor}
    (hx : physicalTapeReducesTo x y) (hy : physicalTapeReducesTo y z) :
    physicalTapeReducesTo x z := by
  apply physicalRecursiveIn_subst hx
  intro g hg
  have he : g=physicalTapeOracle y := hg
  exact he.symm ▸ hy

end InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Function
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.Chapter8.MissingMass
open InvariantsUniversality.InvariantChoice.FiniteSlices
open Part

namespace InvariantsUniversality.Chapter8.DegreeObstructions

def tapeNat (x : Tape) : ℕ→ℕ := fun n=>(x n).toNat

abbrev TotalRecursiveIn (O : Set (ℕ→.ℕ)) (f : ℕ→ℕ) :=
  Nat.RecursiveIn O (fun n=>Part.some (f n))

abbrev tapeOracle (x : Tape) : Set (ℕ→.ℕ) := {fun n=>Part.some (tapeNat x n)}

def ActualTuringLe (x y : Tape) : Prop := TotalRecursiveIn (tapeOracle y) (tapeNat x)

theorem ActualTuringLe.refl (x : Tape) : ActualTuringLe x x := Nat.RecursiveIn.oracle _ rfl

theorem ActualTuringLe.trans {x y z : Tape} (xy : ActualTuringLe x y)
    (yz : ActualTuringLe y z) : ActualTuringLe x z :=
  physicalTapeReducesTo_trans xy yz

def actualDegreeSetoid : Setoid Tape where
  r x y := ActualTuringLe x y ∧ ActualTuringLe y x
  iseqv := ⟨fun x=>⟨ActualTuringLe.refl x,ActualTuringLe.refl x⟩,
    fun h=>⟨h.2,h.1⟩,fun h g=>⟨h.1.trans g.1,g.2.trans h.2⟩⟩

abbrev ActualDegrees := Quotient actualDegreeSetoid

def actualDegree (x : Tape) : QuotientCarrier ActualDegrees := Quotient.mk actualDegreeSetoid x

theorem actualDegree_surjective : Surjective actualDegree := Quotient.mk_surjective

theorem actualDegree_eq_iff (x y : Tape) :
    actualDegree x=actualDegree y ↔ ActualTuringLe x y ∧ ActualTuringLe y x := Quotient.eq

private theorem actualFiniteMask_recursive {O : Set (ℕ→.ℕ)} (N : ℕ) (g : Tape)
    (h : ∀ i ≥ N,g i=false) : ActualTotalRecursiveIn O (tapeNat g) := by
  induction N generalizing g with
  | zero =>
    convert (ActualTotalRecursiveIn.zero (O:=O)) using 1
    funext i
    simp [tapeNat,h i (Nat.zero_le i)]
  | succ n ih =>
    let g₀ : Tape := fun i=>if i=n then false else g i
    have h₀ (i : ℕ) (hi : n ≤ i) : g₀ i=false := by
      by_cases he : i=n
      · simp [g₀,he]
      · have hn : n+1 ≤ i := by omega
        simp [g₀,he,h i hn]
    apply recursiveIn_pointwise_eq (ActualTotalRecursiveIn.branchEqConst n
      ActualTotalRecursiveIn.id (ActualTotalRecursiveIn.const (g n).toNat) (ih g₀ h₀))
    intro i
    by_cases he : i=n
    · subst i
      simp [tapeNat]
    · simp [tapeNat,g₀,he]

theorem actual_turing_finite_flip (x g : Tape) (finite : ∃ n : ℕ,∀ i ≥ n,g i=false) :
    ActualTuringLe (rawXor g x) x := by
  obtain ⟨n,hn⟩:=finite
  have hG : ActualTotalRecursiveIn (tapeOracle x) (tapeNat g) := actualFiniteMask_recursive n g hn
  have hX : ActualTotalRecursiveIn (tapeOracle x) (tapeNat x) := Nat.RecursiveIn.oracle _ rfl
  apply recursiveIn_pointwise_eq (ActualTotalRecursiveIn.comp
    (ActualTotalRecursiveIn.modConst (show 0<2 by decide)) (ActualTotalRecursiveIn.sum hG hX))
  intro i
  change Part.some (((g i).toNat+(x i).toNat)%2)=Part.some ((rawXor g x i).toNat)
  cases hg : g i <;> cases hx : x i <;> simp [rawXor,hg,hx]

theorem actual_degree_finite_flip (x g : Tape) (finite : ∃ n : ℕ,∀ i ≥ n,g i=false) :
    actualDegree (rawXor g x)=actualDegree x := by
  rw [actualDegree_eq_iff]
  refine ⟨actual_turing_finite_flip x g finite,?_⟩
  have h := actual_turing_finite_flip (rawXor g x) g finite
  rwa [rawXor_add_cancel] at h

end InvariantsUniversality.Chapter8.DegreeObstructions

open Set Function MeasureTheory
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.Chapter8.MissingMass
open InvariantsUniversality.Chapter8.LocalSelection
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal BigOperators
namespace InvariantsUniversality.Chapter8.OrdinaryAD

abbrev StrategyI (X Y : Type) := (n : ℕ) → (Fin n → Y) → X
abbrev StrategyII (X Y : Type) := (n : ℕ) → (Fin (n+1) → X) → Y

def playI {X Y : Type} (s : StrategyI X Y) (y : ℕ → Y) (n : ℕ) : X × Y :=
  (s n (fun i => y i), y n)

def playII {X Y : Type} (s : StrategyII X Y) (x : ℕ → X) (n : ℕ) : X × Y :=
  (x n, s n (fun i => x i))

def Determined {X Y : Type} (P : (ℕ → X × Y) → Prop) : Prop :=
  (∃ s : StrategyI X Y, ∀ y, P (playI s y)) ∨
    ∃ s : StrategyII X Y, ∀ x, ¬ P (playII s x)

def flatten (z : ℕ → ℕ × ℕ) (n : ℕ) : ℕ :=
  if n % 2 = 0 then (z (n/2)).1 else (z (n/2)).2

def groupRounds (z : ℕ → ℕ) (n : ℕ) : ℕ × ℕ := (z (2*n),z (2*n+1))

@[simp] theorem groupRounds_flatten (z : ℕ → ℕ × ℕ) : groupRounds (flatten z) = z := by
  funext n
  have h₀ : 2*n % 2 = 0 := by omega
  have q₀ : 2*n / 2 = n := by omega
  have q₁ : (2*n+1) / 2 = n := by omega
  simp [groupRounds,flatten,h₀,q₀,q₁]

/-- Ordinary AD: every arbitrary subset of Baire space is an alternating
natural-move payoff. Strategies can use the opponent's finite history since
their own previous actions are recursively recovered from it. -/
def NaturalAD : Prop := ∀ W : Set (ℕ → ℕ), Determined (fun z => flatten z ∈ W)

theorem naturalAD_rounds (ad : NaturalAD) (P : (ℕ → ℕ × ℕ) → Prop) : Determined P := by
  simpa only [Set.mem_ofPred_eq, groupRounds_flatten] using
    ad {w | P (groupRounds w)}

private theorem determined_transport (ad : NaturalAD)
    {X Y : Type} (eX : X → ℕ) (dX : ℕ → X) (hX : LeftInverse dX eX)
    (eY : Y → ℕ) (dY : ℕ → Y) (hY : LeftInverse dY eY)
    (P : (ℕ → X × Y) → Prop) : Determined P := by
  rcases naturalAD_rounds ad (fun z => P (fun n => (dX (z n).1, dY (z n).2))) with ⟨s, hs⟩ | ⟨s, hs⟩
  · let t : StrategyI X Y := fun n y => dX (s n (fun i => eY (y i)))
    refine Or.inl ⟨t, fun y => ?_⟩
    let yn : ℕ → ℕ := fun n => eY (y n)
    have he : (fun n => (dX (playI s yn n).1,dY (playI s yn n).2)) = playI t y := by
      funext n
      exact Prod.ext rfl (hY (y n))
    exact he ▸ hs yn
  · let t : StrategyII X Y := fun n x => dY (s n (fun i => eX (x i)))
    refine Or.inr ⟨t, fun x => ?_⟩
    let xn : ℕ → ℕ := fun n => eX (x n)
    have he : (fun n => (dX (playII s xn n).1,dY (playII s xn n).2)) = playII t x := by
      funext n
      exact Prod.ext (hX (x n)) rfl
    exact he ▸ hs xn

theorem determined_encodable (ad : NaturalAD) {X Y : Type}
    [Encodable X] [Encodable Y] (x₀ : X) (y₀ : Y)
    (P : (ℕ → X × Y) → Prop) : Determined P := by
  exact determined_transport ad Encodable.encode
    (fun n => (Encodable.decode n).getD x₀) (fun x => by simp)
    Encodable.encode (fun n => (Encodable.decode n).getD y₀) (fun y => by simp) P

def history {X : Type} (x : ℕ → X) (n : ℕ) : List X :=
  List.ofFn (fun i : Fin n => x i)

@[simp] theorem history_zero {X : Type} (x : ℕ → X) : history x 0 = [] := by
  simp [history]

@[simp] theorem history_succ {X : Type} (x : ℕ → X) (n : ℕ) :
    history x (n+1) = history x n ++ [x n] := by
  simp only [history, List.ofFn_succ', List.concat_eq_append]
  rfl

@[simp] theorem history_length {X : Type} (x : ℕ → X) (n : ℕ) :
    (history x n).length = n := List.length_ofFn


def FullHistoryNaturalAD : Prop :=
  ∀ W : Set (ℕ → ℕ),
    (∃ s : List (ℕ × ℕ) → ℕ, ∀ z : ℕ → ℕ × ℕ,
      (∀ n, (z n).1 = s (history z n)) → flatten z ∈ W) ∨
    ∃ s : List (ℕ × ℕ) → ℕ → ℕ, ∀ z : ℕ → ℕ × ℕ,
      (∀ n, (z n).2 = s (history z n) (z n).1) → flatten z ∉ W

private def fullHistI (s : List (ℕ × ℕ) → ℕ) (y : ℕ → ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n+1 => fullHistI s y n ++ [(s (fullHistI s y n), y n)]

private def fullHistII (s : List (ℕ × ℕ) → ℕ → ℕ) (x : ℕ → ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n+1 => fullHistII s x n ++ [(x n, s (fullHistII s x n) (x n))]

private theorem fullHistI_congr (s : List (ℕ × ℕ) → ℕ) {y y' : ℕ → ℕ} {n : ℕ}
    (h : ∀ j < n, y j = y' j) : fullHistI s y n = fullHistI s y' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fullHistI, fullHistI, ih (fun j hj => h j (hj.trans (Nat.lt_succ_self n))),
      h n (Nat.lt_succ_self n)]

private theorem fullHistII_congr (s : List (ℕ × ℕ) → ℕ → ℕ) {x x' : ℕ → ℕ} {n : ℕ}
    (h : ∀ j < n, x j = x' j) : fullHistII s x n = fullHistII s x' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fullHistII, fullHistII, ih (fun j hj => h j (hj.trans (Nat.lt_succ_self n))),
      h n (Nat.lt_succ_self n)]

private def padNat {n : ℕ} (w : Fin n → ℕ) (k : ℕ) : ℕ :=
  if h : k < n then w ⟨k,h⟩ else 0

theorem naturalAD_of_fullHistory (ad : FullHistoryNaturalAD) : NaturalAD := by
  intro W
  rcases ad W with ⟨S,hS⟩ | ⟨S,hS⟩
  · let s : StrategyI ℕ ℕ := fun n w => S (fullHistI S (padNat w) n)
    refine Or.inl ⟨s, fun y => hS (playI s y) ?_⟩
    have read (n : ℕ) : (playI s y n).1 = S (fullHistI S y n) := by
      change S (fullHistI S (padNat (fun i : Fin n => y i)) n) = _
      rw [fullHistI_congr S (y := padNat (fun i : Fin n => y i)) (y' := y)
        (fun j hj => by simp only [padNat, dite_eq_left hj])]
    have exactHistory (n : ℕ) : history (playI s y) n = fullHistI S y n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [history_succ, fullHistI, ih]
        exact congrArg (fun a => fullHistI S y n ++ [(a,y n)]) (read n)
    exact fun n => (read n).trans (congrArg S (exactHistory n).symm)
  · let s : StrategyII ℕ ℕ := fun n w => S (fullHistII S (padNat w) n) (w (Fin.last n))
    refine Or.inr ⟨s, fun x => hS (playII s x) ?_⟩
    have read (n : ℕ) : (playII s x n).2 = S (fullHistII S x n) (x n) := by
      change S (fullHistII S (padNat (fun i : Fin (n+1) => x i)) n) (x n) = _
      rw [fullHistII_congr S (x := padNat (fun i : Fin (n+1) => x i)) (x' := x)
        (fun j hj => by simp only [padNat, dite_eq_left (hj.trans (Nat.lt_succ_self n))])]
    have exactHistory (n : ℕ) : history (playII s x) n = fullHistII S x n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [history_succ, fullHistII, ih]
        exact congrArg (fun b => fullHistII S x n ++ [(x n,b)]) (read n)
    exact fun n => (read n).trans (congrArg (fun H => S H (x n)) (exactHistory n).symm)

abbrev LegalI (X Y : Type) := List (X × Y) → X → Prop
abbrev LegalII (X Y : Type) := List (X × Y) → X → Y → Prop

def Before {X Y : Type} (I : LegalI X Y) (J : LegalII X Y)
    (z : ℕ → X × Y) (n : ℕ) : Prop :=
  ∀ j < n, I (history z j) (z j).1 ∧ J (history z j) (z j).1 (z j).2

/-- The first illegal move loses immediately; if all moves are legal, use P. -/
def guardedPayoff {X Y : Type} (I : LegalI X Y) (J : LegalII X Y)
    (P : (ℕ → X × Y) → Prop) (z : ℕ → X × Y) : Prop :=
  (∃ k, Before I J z k ∧ I (history z k) (z k).1 ∧ ¬ J (history z k) (z k).1 (z k).2) ∨
    (∀ n, I (history z n) (z n).1 ∧ J (history z n) (z n).1 (z n).2) ∧ P z

theorem guarded_I_legal {X Y : Type} {I : LegalI X Y} {J : LegalII X Y}
    {P : (ℕ → X × Y) → Prop} {z : ℕ → X × Y} (win : guardedPayoff I J P z)
    {n : ℕ} (h : Before I J z n) : I (history z n) (z n).1 := by
  rcases win with ⟨k,hk,hi,hj⟩ | ⟨all,_⟩
  · rcases lt_trichotomy k n with lt | he | gt
    · exact (hj (h k lt).2).elim
    · simpa only [he] using hi
    · exact (hk n gt).1
  · exact (all n).1

theorem guarded_II_legal {X Y : Type} {I : LegalI X Y} {J : LegalII X Y}
    {P : (ℕ → X × Y) → Prop} {z : ℕ → X × Y} (win : ¬ guardedPayoff I J P z)
    {n : ℕ} (h : Before I J z n) (hi : I (history z n) (z n).1) :
    J (history z n) (z n).1 (z n).2 := by
  by_contra hj
  exact win (Or.inl ⟨n,h,hi,hj⟩)

theorem guarded_I_payoff {X Y : Type} {I : LegalI X Y} {J : LegalII X Y}
    {P : (ℕ → X × Y) → Prop} {z : ℕ → X × Y} (win : guardedPayoff I J P z)
    (hj : ∀ n, J (history z n) (z n).1 (z n).2) : P z := by
  rcases win with ⟨k,_,_,hn⟩ | ⟨_,ok⟩
  · exact (hn (hj k)).elim
  · exact ok

theorem guarded_II_payoff {X Y : Type} {I : LegalI X Y} {J : LegalII X Y}
    {P : (ℕ → X × Y) → Prop} {z : ℕ → X × Y} (win : ¬ guardedPayoff I J P z)
    (all : ∀ n, I (history z n) (z n).1 ∧ J (history z n) (z n).1 (z n).2) :
    ¬ P z := fun h => win (Or.inr ⟨all,h⟩)

theorem measureSelectionGames_of_naturalAD (ad : NaturalAD) (R : Tape → Tape → Prop) :
    MeasureSelectionGames R := by
  intro A ε _ _
  let I : LegalI (Bool × Bool) ClopenCode := fun _ _ => True
  let J : LegalII (Bool × Bool) ClopenCode := fun H _ C => fairHaar C.carrier ≤ ε H.length
  let P : (ℕ → (Bool × Bool) × ClopenCode) → Prop := fun z =>
    let r : Tape := fun n => (z n).1.1
    let t : Tape := fun n => (z n).1.2
    r ∈ A ∧ R r t ∧ ∀ n, r ∉ (z n).2.carrier
  rcases determined_encodable ad (false,false) (∅ : ClopenCode) (guardedPayoff I J P) with
    ⟨s, hs⟩ | ⟨s, hs⟩
  · refine Or.inl ⟨s, fun bans h => ?_⟩
    exact guarded_I_payoff (hs bans) (by simpa only [J, playI, history_length, measureLegalBans] using h)
  · refine Or.inr ⟨s, fun xs => ?_⟩
    have all (n : ℕ) : Before I J (playII s xs) n := by
      induction n with
      | zero => intro j h; omega
      | succ n ih =>
          intro j h
          rcases Nat.lt_succ_iff_lt_or_eq.mp h with lt | e
          · exact ih j lt
          · subst j
            exact ⟨trivial, guarded_II_legal (hs xs) ih trivial⟩
    have both (n : ℕ) := all (n+1) n (Nat.lt_succ_self n)
    exact ⟨fun n => by simpa only [J, playII, history_length, measureSelectionBan] using (both n).2,
      guarded_II_payoff (hs xs) both⟩

private def claimPair : Claim ≃ ℚ × ℚ where
  toFun c := (c false,c true)
  invFun p b := if b then p.2 else p.1
  left_inv c := by funext b; cases b <;> rfl
  right_inv p := by cases p; rfl

local instance : Encodable Claim := Encodable.ofEquiv _ claimPair

private def asRound (p : Claim × Bool) : Round := ⟨p.1,p.2⟩

private def rawHistory (z : ℕ → Claim × Bool) (n : ℕ) : History :=
  (history z n).map asRound

@[simp] private theorem rawHistory_succ (z : ℕ → Claim × Bool) (n : ℕ) :
    rawHistory z (n+1) = rawHistory z n ++ [asRound (z n)] := by
  simp [rawHistory]

private def budgetI (ρ : Measure Tape) (v : ℚ) : LegalI Claim Bool :=
  fun H c => LegalClaim ρ v (H.map asRound) c

private def budgetII : LegalII Claim Bool := fun _ c b => 0 < c b

private def Iread (s : StrategyI Claim Bool) (H : History) : Claim :=
  s H.length (fun i => H[(i : ℕ)].answer)

private def IIread (s : StrategyII Claim Bool) (H : History) (c : Claim) : Bool :=
  s H.length (fun i => if h : (i : ℕ) < H.length then H[(i : ℕ)].ask else c)

private def extendHistory {A : Type} (H : History) (f : Round → A) (d : A)
    (n : ℕ) : A :=
  if h : n < H.length then f H[n] else d

@[simp] private theorem extendHistory_prefix {A : Type} (H : History) (f : Round → A)
    (d : A) : history (extendHistory H f d) H.length = H.map f := by
  simp only [history, extendHistory, Fin.isLt, dite_eq_left]
  exact List.ofFn_getElem_eq_map H f

private theorem prefix_values {A : Type} {H : History} {p : ℕ → A} {f : Round → A}
    (hp : history p H.length = H.map f) :
    (fun i : Fin H.length => p i) = (fun i : Fin H.length => f H[(i : ℕ)]) := by
  apply List.ofFn_injective
  exact hp.trans (List.ofFn_getElem_eq_map H f).symm

private theorem prefix_append_values {A : Type} {H : History} {r : Round}
    {p : ℕ → A} {f : Round → A}
    (hp : history p (H++[r]).length = (H++[r]).map f) :
    history p H.length = H.map f ∧ p H.length = f r := by
  have h : history p H.length ++ [p H.length] = H.map f ++ [f r] := by
    simpa only [List.length_append, List.length_singleton, history_succ, List.map_append,
      List.map_cons, List.map_nil] using hp
  obtain ⟨h₁,h₂⟩ := List.append_inj h (by simp)
  exact ⟨h₁,(List.cons.inj h₂).1⟩

private theorem I_move {s : StrategyI Claim Bool} {H : History} {p : Tape}
    (hp : history p H.length = H.map Round.answer) :
    (playI s p H.length).1 = Iread s H := by
  unfold playI Iread
  rw [prefix_values hp]

private theorem II_move {s : StrategyII Claim Bool} {H : History}
    {p : ℕ → Claim} {c : Claim}
    (hp : history p H.length = H.map Round.ask) (hc : p H.length = c) :
    (playII s p H.length).2 = IIread s H c := by
  unfold playII IIread
  change s H.length (fun i => p i) =
    s H.length (fun i => if h : (i : ℕ) < H.length then H[(i : ℕ)].ask else c)
  congr 1
  funext i
  by_cases hi : (i : ℕ) < H.length
  · rw [dite_eq_left hi]
    exact congrFun (prefix_values hp) ⟨i,hi⟩
  · rw [dite_eq_right hi]
    have ei : (i : ℕ) = H.length := by have := i.isLt; omega
    rw [ei, hc]

private theorem raw_prefix_I (ρ : Measure Tape) (v : ℚ) (s : StrategyI Claim Bool)
    (p : Tape) {H : History} (ok : LegalFollowing ρ v (AgreesI (Iread s)) H)
    (hp : history p H.length = H.map Round.answer) :
    rawHistory (playI s p) H.length = H ∧ Before (budgetI ρ v) budgetII (playI s p) H.length := by
  induction ok with
  | nil => simp [rawHistory,Before]
  | @append H c b old hi hj ha ih =>
    change c = Iread s H at ha
    obtain ⟨hprefix,hb⟩ := prefix_append_values hp
    obtain ⟨hH,hbefore⟩ := ih hprefix
    have first : (playI s p H.length).1 = c := (I_move hprefix).trans ha.symm
    have second : (playI s p H.length).2 = b := hb
    refine ⟨?_,?_⟩
    · simp only [List.length_append, List.length_singleton,rawHistory_succ,hH,asRound,first,second]
    · intro j hj'
      rw [List.length_append,List.length_singleton] at hj'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with lt | e
      · exact hbefore j lt
      · subst j
        refine ⟨?_, by simpa only [budgetII, first, second] using hj⟩
        change LegalClaim ρ v (rawHistory (playI s p) H.length) (playI s p H.length).1
        rwa [hH, first]

private theorem raw_prefix_II (ρ : Measure Tape) (v : ℚ) (s : StrategyII Claim Bool)
    (p : ℕ → Claim) {H : History} (ok : LegalFollowing ρ v (AgreesII (IIread s)) H)
    (hp : history p H.length = H.map Round.ask) :
    rawHistory (playII s p) H.length = H ∧ Before (budgetI ρ v) budgetII (playII s p) H.length := by
  induction ok with
  | nil => simp [rawHistory,Before]
  | @append H c b old hi hj ha ih =>
    change b = IIread s H c at ha
    obtain ⟨hprefix,hc⟩ := prefix_append_values hp
    obtain ⟨hH,hbefore⟩ := ih hprefix
    have first : (playII s p H.length).1 = c := hc
    have second : (playII s p H.length).2 = b := (II_move hprefix hc).trans ha.symm
    refine ⟨?_,?_⟩
    · simp only [List.length_append, List.length_singleton,rawHistory_succ,hH,asRound,first,second]
    · intro j hj'
      rw [List.length_append,List.length_singleton] at hj'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with lt | e
      · exact hbefore j lt
      · subst j
        refine ⟨?_, by simpa only [budgetII, first, second] using hj⟩
        change LegalClaim ρ v (rawHistory (playII s p) H.length) (playII s p H.length).1
        rwa [hH, first]

private theorem transcript_claims {x : Tape} {H : ℕ → History}
    (step : ∀ n, ∃ c : Claim, H (n+1) = H n ++ [⟨c,x n⟩]) :
    ∃ c : ℕ → Claim, ∀ n, H (n+1) = H n ++ [⟨c n,x n⟩] := by
  let c (n : ℕ) : Claim := (H (n+1)).getLast?.elim (fun _ => 0) Round.ask
  refine ⟨c, fun n => ?_⟩
  obtain ⟨u,hu⟩ := step n
  have eq : c n = u := by
    change (H (n+1)).getLast?.elim (fun _ => 0) Round.ask = u
    rw [hu,List.getLast?_append_of_ne_nil _ (by simp)]
    rfl
  rwa [eq]

private theorem transcript_reads {f : Type} (read : Round → f) {H : ℕ → History}
    {w : ℕ → f} {r : ℕ → Round} (h₀ : H 0 = [])
    (step : ∀ n, H (n+1) = H n ++ [r n]) (read_step : ∀ n, read (r n) = w n) :
    ∀ n, (H n).length = n ∧ history w n = (H n).map read := by
  intro n
  induction n with
  | zero => simp [h₀]
  | succ n ih => simp only [step n, List.length_append, List.length_singleton, ih.1,
      history_succ, List.map_append, List.map_cons, List.map_nil, ih.2, read_step n, and_self]

theorem budgetGameDetermined_of_naturalAD (ad : NaturalAD)
    (ρ : Measure Tape) (v : ℚ) (A : Set Tape) : BudgetGameDetermined ρ v A := by
  let I := budgetI ρ v
  let J := budgetII
  let P : (ℕ → Claim × Bool) → Prop := fun z => (fun n => (z n).2) ∈ A
  rcases determined_encodable ad (fun _ : Bool => (0 : ℚ)) false (guardedPayoff I J P) with
    ⟨s, hs⟩ | ⟨s, hs⟩
  · refine Or.inl ⟨Iread s, ?_, ?_⟩
    · intro H ok
      let p := extendHistory H Round.answer false
      have hp : history p H.length = H.map Round.answer := extendHistory_prefix ..
      obtain ⟨hH,hbefore⟩ := raw_prefix_I ρ v s p ok hp
      have this := guarded_I_legal (hs p) hbefore
      change LegalClaim ρ v (rawHistory (playI s p) H.length) (playI s p H.length).1 at this
      rwa [hH, I_move hp] at this
    · intro x H play
      obtain ⟨c,hc⟩ := transcript_claims (fun n => (play.2 n).2)
      have reads := transcript_reads Round.answer play.1 hc (fun n => rfl)
      have all (n : ℕ) : Before I J (playI s x) n := by
        have hp : history x (H n).length = (H n).map Round.answer := by
          rw [(reads n).1]; exact (reads n).2
        simpa only [(reads n).1] using (raw_prefix_I ρ v s x (play.2 n).1 hp).2
      exact guarded_I_payoff (hs x) (fun n => (all (n+1) n (Nat.lt_succ_self n)).2)
  · refine Or.inr ⟨IIread s, ?_, ?_⟩
    · intro H ok c legal
      let E : History := H ++ [⟨c,false⟩]
      let p := extendHistory E Round.ask (fun _ => 0)
      have hp : history p E.length = E.map Round.ask := extendHistory_prefix ..
      obtain ⟨hpre,hc⟩ := prefix_append_values hp
      obtain ⟨hH,hbefore⟩ := raw_prefix_II ρ v s p ok hpre
      have first : (playII s p H.length).1 = c := hc
      have hi : I (history (playII s p) H.length) (playII s p H.length).1 := by
        change LegalClaim ρ v (rawHistory (playII s p) H.length) (playII s p H.length).1
        rwa [hH, first]
      have this := guarded_II_legal (hs p) hbefore hi
      simpa only [J,budgetII,first,II_move hpre hc] using this
    · intro x H play
      obtain ⟨c,hc⟩ := transcript_claims (fun n => (play.2 n).2)
      have reads := transcript_reads Round.ask play.1 hc (fun n => rfl)
      have matchHist (n : ℕ) : rawHistory (playII s c) n = H n ∧
          Before I J (playII s c) n := by
        have hp : history c (H n).length = (H n).map Round.ask := by
          rw [(reads n).1]; exact (reads n).2
        simpa only [(reads n).1] using raw_prefix_II ρ v s c (play.2 n).1 hp
      have eqBits : (fun n => (playII s c n).2) = x := by
        funext n
        have eq := (matchHist (n+1)).1
        rw [rawHistory_succ, (matchHist n).1, hc n] at eq
        exact congrArg Round.answer (List.cons.inj (List.append_cancel_left eq)).1
      have no := guarded_II_payoff (hs c) (fun n => (matchHist (n+1)).2 n (Nat.lt_succ_self n))
      change (fun n => (playII s c n).2) ∉ A at no
      rwa [eqBits] at no

theorem rawTapeDeterminacy_of_naturalAD (ad : NaturalAD) : RawTapeDeterminacy := by
  intro ρ _ A v _ _
  exact budgetGameDetermined_of_naturalAD ad ρ v _


/-- The same ordinary AD hypothesis provides both actual game families.
In particular its second component applies to each finite-roster request. -/
theorem chapter8_game_instances_of_naturalAD (ad : NaturalAD) :
    RawTapeDeterminacy ∧ ∀ R : Tape → Tape → Prop, MeasureSelectionGames R :=
  ⟨rawTapeDeterminacy_of_naturalAD ad, fun R => measureSelectionGames_of_naturalAD ad R⟩

theorem chapter8_game_instances_of_fullHistoryAD (ad : FullHistoryNaturalAD) :
    RawTapeDeterminacy ∧ ∀ R : Tape → Tape → Prop, MeasureSelectionGames R :=
  chapter8_game_instances_of_naturalAD (naturalAD_of_fullHistory ad)

end InvariantsUniversality.Chapter8.OrdinaryAD






open Set Function Filter MeasureTheory Topology TopologicalSpace MeasurableSpace
open scoped ENNReal Topology symmDiff

namespace InvariantsUniversality.InvariantChoice.FiniteHead

open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.UltrafilterRepresentation (rawCylinderBank rawCylinderBank_basis)
open InvariantsUniversality.Chapter8.ClassHitTests (bitCylinder)
open InvariantsUniversality.JPCube (fairHaar)

/-- A physical finite read is a predicate insensitive to every bit after n. -/
def PrefixDetermined (n : ℕ) (s : Set Tape) : Prop :=
  ∀ x y : Tape, (∀ k < n, x k = y k) → (x ∈ s ↔ y ∈ s)

def physicalReadAlgebra : Set (Set Tape) :=
  {s | ∃ n : ℕ, PrefixDetermined n s}

theorem prefixDetermined_open {n : ℕ} {s : Set Tape} (h : PrefixDetermined n s) :
    IsOpen s := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have sub : PiNat.cylinder x n ⊆ s := by
    intro y hy
    have eq : ∀ k < n, x k = y k := fun k hk =>
      (show y k = x k from hy k hk).symm
    exact (h x y eq).mp hx
  have self : x ∈ PiNat.cylinder x n := fun _ _ => rfl
  exact Filter.mem_of_superset ((PiNat.isOpen_cylinder (fun _ : ℕ => Bool) x n).mem_nhds self) sub

theorem physicalReadAlgebra_isSetAlgebra : IsSetAlgebra physicalReadAlgebra where
  empty_mem := ⟨0, fun _ _ _ => Iff.rfl⟩
  compl_mem := by
    rintro s ⟨n,h⟩
    exact ⟨n,fun x y e => not_congr (h x y e)⟩
  union_mem := by
    rintro s t ⟨n,h⟩ ⟨m,j⟩
    refine ⟨max n m,fun x y e => ?_⟩
    exact or_congr
      (h x y (fun k hk => e k (lt_of_lt_of_le hk (le_max_left n m))))
      (j x y (fun k hk => e k (lt_of_lt_of_le hk (le_max_right n m))))

theorem rawCylinderBank_sub_physicalReadAlgebra : rawCylinderBank ⊆ physicalReadAlgebra := by
  rintro _ ⟨n,a,rfl⟩
  refine ⟨n,fun x y e => ?_⟩
  change (∀ i : Fin n,x i = a i) ↔ (∀ i : Fin n,y i = a i)
  exact forall_congr' (fun i => by rw [e i i.isLt])

theorem physicalReadAlgebra_generates :
    (inferInstance : MeasurableSpace Tape) = MeasurableSpace.generateFrom physicalReadAlgebra := by
  refine le_antisymm ?_ ?_
  · exact ((BorelSpace.measurable_eq : (inferInstance : MeasurableSpace Tape) = borel _).trans
        rawCylinderBank_basis.borel_eq_generateFrom).le.trans
      (MeasurableSpace.generateFrom_mono rawCylinderBank_sub_physicalReadAlgebra)
  · apply MeasurableSpace.generateFrom_le
    rintro s ⟨n,h⟩
    exact (prefixDetermined_open h).measurableSet

theorem physicalReadAlgebra_dense : fairHaar.MeasureDense physicalReadAlgebra :=
  Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite fairHaar
    physicalReadAlgebra_isSetAlgebra physicalReadAlgebra_generates

/-- Uniformly adequate finite raw cylinder approximation, not an assumed row law. -/
theorem finite_read_approximates_borel_event {s : Set Tape} (h : MeasurableSet s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ t : Set Tape, PrefixDetermined n t ∧ fairHaar (s ∆ t) < ENNReal.ofReal ε := by
  obtain ⟨t,⟨n,hn⟩,ht⟩ := physicalReadAlgebra_dense.approx s h (measure_ne_top fairHaar s) ε hε
  exact ⟨n,t,hn,ht⟩

#print axioms physicalReadAlgebra_generates
#print axioms finite_read_approximates_borel_event

open InvariantsUniversality.Chapter8.ClassHitTests (rawXor)
open InvariantsUniversality.Chapter8.UltrafilterRepresentation (fair_preimage_raw_flip_null)

/-- Nearby actual masks move every fixed Borel event by arbitrarily
small fair measure, uniformly in the base mask. The prefix n is a
physical input read, not an appeal to a weak convergence theorem. -/
theorem fair_xor_preimage_uniform_symmDiff {s : Set Tape} (hs : MeasurableSet s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ g h : Tape, (∀ k < n,g k = h k) →
      fairHaar ((rawXor g ⁻¹' s) ∆ (rawXor h ⁻¹' s)) ≤ ENNReal.ofReal ε + ENNReal.ofReal ε := by
  obtain ⟨n,t,ht,close⟩ := finite_read_approximates_borel_event hs hε
  have mt := (prefixDetermined_open ht).measurableSet
  refine ⟨n,fun g h eq => ?_⟩
  have same : rawXor g ⁻¹' t = rawXor h ⁻¹' t := by
    ext r
    exact ht (rawXor g r) (rawXor h r) (fun k hk => by simp only [rawXor,eq k hk])
  have rightEq : (rawXor g ⁻¹' t) ∆ (rawXor h ⁻¹' s) =
      (rawXor h ⁻¹' s) ∆ (rawXor h ⁻¹' t) :=
    (congrArg (fun u => u ∆ (rawXor h ⁻¹' s)) same).trans (symmDiff_comm _ _)
  calc
    _ ≤ fairHaar (((rawXor g ⁻¹' s) ∆ (rawXor g ⁻¹' t)) ∪
        ((rawXor g ⁻¹' t) ∆ (rawXor h ⁻¹' s))) :=
      measure_mono (symmDiff_triangle _ _ _)
    _ = fairHaar (((rawXor g ⁻¹' s) ∆ (rawXor g ⁻¹' t)) ∪
        ((rawXor h ⁻¹' s) ∆ (rawXor h ⁻¹' t))) :=
      congrArg (fun u : Set Tape => fairHaar (((rawXor g ⁻¹' s) ∆ (rawXor g ⁻¹' t)) ∪ u)) rightEq
    _ ≤ fairHaar ((rawXor g ⁻¹' s) ∆ (rawXor g ⁻¹' t)) +
        fairHaar ((rawXor h ⁻¹' s) ∆ (rawXor h ⁻¹' t)) :=
      measure_union_le _ _
    _ = fairHaar (s ∆ t) + fairHaar (s ∆ t) := by
      rw [← preimage_symmDiff, ← preimage_symmDiff,
        fair_preimage_raw_flip_null g (hs.symmDiff mt).nullMeasurableSet,
        fair_preimage_raw_flip_null h (hs.symmDiff mt).nullMeasurableSet]
    _ ≤ _ := add_le_add close.le close.le

#print axioms fair_xor_preimage_uniform_symmDiff

end InvariantsUniversality.InvariantChoice.FiniteHead


open Set Function Filter MeasureTheory

namespace InvariantsUniversality.InvariantChoice.FiniteHead

open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.MissingMass
  (RawTapeDeterminacy split split_join join_split split_continuous join_continuous split_fair_independent)
private abbrev realJoin := InvariantsUniversality.Chapter8.MissingMass.join
open InvariantsUniversality.Chapter8.LocalSelection (MeasureSelectionGames local_selection_measure)
open InvariantsUniversality.JPCube (fairHaar)

/-- A measurable version of each actual raw predicate follows from the
same ordinary-game local selection used to read actual output lists.
The selector is applied to a one-bit truth tag, not a new regularity axiom. -/
theorem actualRawEvent_borel_version (ad : RawTapeDeterminacy)
    (games : ∀ R : Tape → Tape → Prop, MeasureSelectionGames R) (s : Set Tape) :
    ∃ t : Set Tape, MeasurableSet t ∧ t =ᵐ[fairHaar] s := by
  let R (x y : Tape) : Prop := y 0 = true ↔ x ∈ s
  have total : ∀ x, ∃ y,R x y := by
    intro x
    classical
    exact ⟨fun _ => decide (x ∈ s), by simp [R]⟩
  obtain ⟨f,mf,e⟩ := local_selection_measure ad R total (games R)
  let T : Set Tape := {x | f x 0 = true}
  have hT : MeasurableSet T := ((measurable_pi_apply 0).comp mf) (measurableSet_singleton true)
  refine ⟨T,hT,?_⟩
  filter_upwards [e] with x h
  exact propext h

theorem actualRawEvent_nullMeasurable (ad : RawTapeDeterminacy)
    (games : ∀ R : Tape → Tape → Prop, MeasureSelectionGames R) (s : Set Tape) :
    NullMeasurableSet s fairHaar := by
  obtain ⟨t,mt,eq⟩ := actualRawEvent_borel_version ad games s
  exact mt.nullMeasurableSet.congr eq

#print axioms actualRawEvent_borel_version
#print axioms actualRawEvent_nullMeasurable

/-- The verified even/odd fair split transfers the actual raw event
Borel version to arbitrary predicates of two independent fair tapes. -/
theorem actualPairEvent_borel_version (ad : RawTapeDeterminacy)
    (games : ∀ R : Tape → Tape → Prop, MeasureSelectionGames R) (s : Set (Tape × Tape)) :
    ∃ t : Set (Tape × Tape), MeasurableSet t ∧ t =ᵐ[fairHaar.prod fairHaar] s := by
  obtain ⟨U,hU,ea⟩ := actualRawEvent_borel_version ad games (split ⁻¹' s)
  let t := realJoin ⁻¹' U
  let E : Tape ≃ᵐ Tape × Tape :=
    ⟨⟨split,realJoin,join_split,split_join⟩,split_continuous.measurable,join_continuous.measurable⟩
  have emb : MeasurableEmbedding split := E.measurableEmbedding
  refine ⟨t,hU.preimage join_continuous.measurable,?_⟩
  change ∀ᵐ p ∂fairHaar.prod fairHaar,(p ∈ t) = (p ∈ s)
  apply MeasureTheory.ae_iff.mpr
  let bad : Set (Tape × Tape) := {p | ¬ (p ∈ t) = (p ∈ s)}
  change (fairHaar.prod fairHaar) bad = 0
  have eq : split ⁻¹' bad = {r | ¬ (r ∈ U) = (r ∈ split ⁻¹' s)} := by
    ext r
    change (¬ (realJoin (split r) ∈ U) = (split r ∈ s)) ↔
      (¬ (r ∈ U) = (split r ∈ s))
    rw [show realJoin (split r) = r from join_split r]
  have out : fairHaar (split ⁻¹' bad) = 0 := eq.symm ▸ (MeasureTheory.ae_iff.mp ea)
  calc
    (fairHaar.prod fairHaar) bad = (fairHaar.map split) bad :=
      congrArg (fun μ : Measure (Tape × Tape) => μ bad) split_fair_independent.symm
    _ = fairHaar (split ⁻¹' bad) := emb.map_apply _ _
    _ = 0 := out

/-- Actual arbitrary-event Fubini, derived rather than assumed for the
completed fair product. This is precisely the direction needed to
return from conditional class capture to full raw agreement. -/
theorem actualPairEvent_ae_prod_iff (ad : RawTapeDeterminacy)
    (games : ∀ R : Tape → Tape → Prop, MeasureSelectionGames R) (s : Set (Tape × Tape)) :
    (∀ᵐ z ∂fairHaar.prod fairHaar,z ∈ s) ↔ ∀ᵐ x ∂fairHaar,∀ᵐ y ∂fairHaar,(x,y) ∈ s := by
  refine ⟨Measure.ae_ae_of_ae_prod,?_⟩
  intro cond
  obtain ⟨t,mt,same⟩ := actualPairEvent_borel_version ad games s
  have sectionEq : ∀ᵐ x ∂fairHaar,∀ᵐ y ∂fairHaar,t (x,y) = s (x,y) :=
    Measure.ae_ae_of_ae_prod same
  have tCond : ∀ᵐ x ∂fairHaar,∀ᵐ y ∂fairHaar,(x,y) ∈ t := by
    filter_upwards [sectionEq, cond] with x e c
    filter_upwards [e,c] with y eq hc
    exact eq.mpr hc
  have tAlmost := (Measure.ae_prod_mem_iff_ae_ae_mem mt).mpr tCond
  filter_upwards [tAlmost,same] with z h eq
  exact eq.mp h

#print axioms actualPairEvent_borel_version
#print axioms actualPairEvent_ae_prod_iff

end InvariantsUniversality.InvariantChoice.FiniteHead


open Set Function Filter MeasureTheory Topology
open scoped ENNReal Topology

namespace InvariantsUniversality.InvariantChoice.FiniteHead

open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.ClassHitTests
  (rawXor rawXor_translate_cont bitCylinder bitCylinder_isClopen originalFairPrefix844)
open InvariantsUniversality.Chapter8.UltrafilterRepresentation
  (rawCylinderBank rawCylinderBank_basis rawCylinderBank_pi wordExtension flipWord_preimage)
open InvariantsUniversality.JPCube (fairHaar)

/-- The original physical product on arrays is represented without a
change of law by flat fair bits indexed with Nat.pair. This coordinate
cut remembers exactly the first n entire rows, not n flat bits. -/
def rowHeadSplice (n : ℕ) (p : Tape × Tape) : Tape :=
  fun k => if (Nat.unpair k).1 < n then p.1 k else p.2 k

theorem rowHeadSplice_continuous (n : ℕ) : Continuous (rowHeadSplice n) := by
  apply continuous_pi
  intro k
  by_cases h : (Nat.unpair k).1 < n
  · have hf : Continuous (fun p : Tape × Tape => p.1 k) :=
      (continuous_apply k : Continuous (fun x : Tape => x k)).comp continuous_fst
    simpa only [rowHeadSplice,h,ite_true] using hf
  · have hs : Continuous (fun p : Tape × Tape => p.2 k) :=
      (continuous_apply k : Continuous (fun x : Tape => x k)).comp continuous_snd
    simpa only [rowHeadSplice,h,ite_false] using hs

theorem rowHeadSplice_rawXor (n : ℕ) (g : Tape) :
    (rawXor g ∘ rowHeadSplice n) =
      rowHeadSplice n ∘ Prod.map (rawXor g) (rawXor g) := by
  funext p k
  by_cases h : (Nat.unpair k).1 < n <;> simp [rowHeadSplice,rawXor,h]

theorem finite_flip_probability_eq_fairHaar (μ : Measure Tape) [IsProbabilityMeasure μ]
    (inv : ∀ g : Tape,(∃ n : ℕ,∀ k ≥ n,g k = false) → μ.map (rawXor g) = μ) :
    μ = fairHaar := by
  apply MeasureTheory.ext_of_generate_finite rawCylinderBank
    ((BorelSpace.measurable_eq : (inferInstance : MeasurableSpace Tape) = borel _).trans
      rawCylinderBank_basis.borel_eq_generateFrom) rawCylinderBank_pi
  · rintro _ ⟨n,a,rfl⟩
    have m (b : Fin n → Bool) : MeasurableSet (bitCylinder b) :=
      (bitCylinder_isClopen b).1.measurableSet
    have same (b : Fin n → Bool) : μ (bitCylinder b) = μ (bitCylinder a) := by
      let g := rawXor (wordExtension b) (wordExtension a)
      have finite : ∃ N : ℕ, ∀ k ≥ N,g k = false := by
        refine ⟨n,?_⟩
        intro k hk
        simp [g,rawXor,wordExtension,not_lt.mpr hk]
      have eq : rawXor g ⁻¹' bitCylinder a = bitCylinder b := flipWord_preimage b a
      rw [← eq,← Measure.map_apply (rawXor_translate_cont g).measurable (m a),inv g finite]
    have disj : Pairwise (Disjoint on (fun b : Fin n → Bool => bitCylinder b)) := by
      intro a b neq
      apply Set.disjoint_left.mpr
      intro x hx hy
      exact neq (funext fun i => (hx i).symm.trans (hy i))
    have all : (⋃ b : Fin n → Bool, bitCylinder b) = univ := by
      apply eq_univ_of_forall
      intro x
      exact mem_iUnion.mpr ⟨fun i => x i, fun _ => rfl⟩
    have tot : 1 = ((2 : ℝ≥0∞)^n) * μ (bitCylinder a) := by
      have z := measure_iUnion (μ := μ) disj m
      rw [all,measure_univ,tsum_fintype] at z
      simp_rw [same] at z
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin] at z
      simpa [Nat.cast_pow] using z
    have hn : (2 : ℝ≥0∞)^n ≠ 0 := by positivity
    have ht : (2 : ℝ≥0∞)^n ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    have fair : fairHaar (bitCylinder a) = ((2 : ℝ≥0∞)^n)⁻¹ := originalFairPrefix844 n a
    rw [fair]
    calc
      μ (bitCylinder a) = ((2 : ℝ≥0∞)^n)⁻¹ * (((2 : ℝ≥0∞)^n) * μ (bitCylinder a)) := by
        rw [← mul_assoc,ENNReal.inv_mul_cancel hn ht,one_mul]
      _ = _ := by rw [← tot,mul_one]
  · rw [measure_univ,measure_univ]

/-- Replacing every complementary row with a fresh independent fair
row leaves the entire physical array fair. No hidden product hypothesis. -/
theorem rowHeadSplice_preserves (n : ℕ) :
    MeasurePreserving (rowHeadSplice n) (fairHaar.prod fairHaar) fairHaar := by
  let μ := (fairHaar.prod fairHaar).map (rowHeadSplice n)
  let : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  refine ⟨(rowHeadSplice_continuous n).measurable,?_⟩
  change μ = fairHaar
  apply finite_flip_probability_eq_fairHaar μ
  intro g _
  have mg := (rawXor_translate_cont g).measurable
  have shift : (fairHaar.prod fairHaar).map (Prod.map (rawXor g) (rawXor g)) =
      fairHaar.prod fairHaar := by
    have mG : fairHaar.map (rawXor g) = fairHaar :=
      InvariantsUniversality.JPCube.fairHaar_translate g
    rw [← Measure.map_prod_map _ _ mg mg,mG]
  calc
    μ.map (rawXor g) =
        (fairHaar.prod fairHaar).map (rawXor g ∘ rowHeadSplice n) :=
      Measure.map_map mg (rowHeadSplice_continuous n).measurable
    _ = (fairHaar.prod fairHaar).map (rowHeadSplice n ∘
        Prod.map (rawXor g) (rawXor g)) :=
      congrArg (fun f : Tape × Tape → Tape => (fairHaar.prod fairHaar).map f)
        (rowHeadSplice_rawXor n g)
    _ = μ := by
      rw [← Measure.map_map (rowHeadSplice_continuous n).measurable (mg.prodMap mg),shift]

/-- An actual complementary Haar mask creates the same read as an
independent replacement, after a fixed XOR shift by the old tape. -/
def rowTailMask (n : ℕ) (g : Tape) : Tape :=
  fun k => if (Nat.unpair k).1 < n then false else g k

theorem rowHeadSplice_xor_fresh (n : ℕ) (x z : Tape) :
    rowHeadSplice n (x,rawXor x z) = rawXor (rowTailMask n z) x := by
  funext k
  by_cases h : (Nat.unpair k).1 < n
  · simp [rowHeadSplice,rowTailMask,rawXor,h]
  · cases hx : x k <;> cases hz : z k <;> simp [rowHeadSplice,rowTailMask,rawXor,h,hx,hz]

#print axioms finite_flip_probability_eq_fairHaar
#print axioms rowHeadSplice_preserves
#print axioms rowHeadSplice_xor_fresh
end InvariantsUniversality.InvariantChoice.FiniteHead


open Set Function Filter MeasureTheory Topology TopologicalSpace
open scoped ENNReal Topology

namespace InvariantsUniversality.InvariantChoice.FiniteHead

open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.ClassHitTests (rawXor)

private def decodeRowMask (i : ℕ) : Finset ℕ := (Encodable.decode (α := Finset ℕ) i).getD ∅

private theorem decodeRowMask_encode (u : Finset ℕ) :
    decodeRowMask (Encodable.encode u) = u := by simp [decodeRowMask]

/-- The row groups use the discrete topology: one code per finite row
mask. The decoding into the actual flat Cantor tape is continuous. -/
def flatRowMask (g : ℕ → ℕ) : Tape :=
  fun k => decide ((Nat.unpair k).2 ∈ decodeRowMask (g (Nat.unpair k).1))

theorem flatRowMask_continuous : Continuous flatRowMask := by
  apply continuous_pi
  intro k
  exact (continuous_of_discreteTopology :
    Continuous (fun m : ℕ => decide ((Nat.unpair k).2 ∈ decodeRowMask m))).comp
    (continuous_apply (Nat.unpair k).1)

theorem flatRowMask_pair (g : ℕ → ℕ) (i j : ℕ) :
    flatRowMask g (Nat.pair i j) = decide (j ∈ decodeRowMask (g i)) := by
  simp only [flatRowMask,Nat.unpair_pair]

def truncatePhysicalMask (N : ℕ) (g : Tape) : Tape :=
  fun k => if k < N then g k else false

theorem truncatePhysicalMask_tendsto (g : Tape) :
    Tendsto (fun n : ℕ => truncatePhysicalMask n g) atTop (𝓝 g) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (i+1)] with n hn
  simp [truncatePhysicalMask,show i<n by omega]

def ZeroOnRows (n : ℕ) (g : Tape) : Prop :=
  ∀ k : ℕ,(Nat.unpair k).1 < n → g k = false

private def alteredFiniteMaskRow (center : ℕ → ℕ) (g : Tape) (N i : ℕ) : Finset ℕ :=
  (decodeRowMask (center i) ∪ Finset.range N).filter
    (fun j => rawXor (truncatePhysicalMask N g) (flatRowMask center) (Nat.pair i j) = true)

private theorem alteredFiniteMaskRow_exact (center : ℕ → ℕ) (g : Tape) (N i j : ℕ) :
    decide (j ∈ alteredFiniteMaskRow center g N i) =
      rawXor (truncatePhysicalMask N g) (flatRowMask center) (Nat.pair i j) := by
  classical
  by_cases hj : j ∈ decodeRowMask (center i) ∪ Finset.range N
  · simp [alteredFiniteMaskRow,hj]
  · have hOld : j ∉ decodeRowMask (center i) := fun hj' => hj (Finset.mem_union_left _ hj')
    have hN : N ≤ Nat.pair i j := Nat.le_trans
      (Nat.le_of_not_gt (fun hj' => hj (Finset.mem_union_right _ (Finset.mem_range.mpr hj'))))
      (Nat.right_le_pair _ _)
    simp [alteredFiniteMaskRow,hj,rawXor,truncatePhysicalMask,not_lt.mpr hN,flatRowMask_pair,hOld]

/-- Adding a globally finite tail mask to an arbitrary row-finite mask
preserves membership of an initial code cylinder, without assuming a
topological group structure on the natural-number codes. -/
theorem reencode_tail_truncation (center : ℕ → ℕ) (n N : ℕ) (g : Tape) (hg : ZeroOnRows n g) :
    ∃ e : ℕ → ℕ, (∀ i < n,e i = center i) ∧
      flatRowMask e = rawXor (truncatePhysicalMask N g) (flatRowMask center) := by
  let e (i : ℕ) := if i<n then center i else Encodable.encode (alteredFiniteMaskRow center g N i)
  refine ⟨e,fun i hi => ite_eq_left hi,?_⟩
  funext k
  let i := (Nat.unpair k).1
  let j := (Nat.unpair k).2
  have kj : Nat.pair i j = k := Nat.pair_unpair k
  rw [← kj,flatRowMask_pair]
  by_cases hi : i<n
  · have hz : g (Nat.pair i j) = false := hg _ (by rwa [Nat.unpair_pair])
    simp [e,hi,rawXor,truncatePhysicalMask,hz,flatRowMask_pair]
  · rw [show e i = Encodable.encode (alteredFiniteMaskRow center g N i) from ite_eq_right hi,
      decodeRowMask_encode,alteredFiniteMaskRow_exact]

#print axioms flatRowMask_continuous
#print axioms reencode_tail_truncation

/-- A countable small-ball cover of the actual row-coded orbit and
closed physical balls produce one finite head with a uniform bound on
all complementary Haar masks. Closedness is on the untruncated Cantor
tape, so no limit of coupled measures is needed. -/
theorem uniform_physical_tail_of_closed_orbit_cover
    (d : Tape → Tape → ℝ≥0∞) (radius : ℝ≥0∞)
    (triangle : ∀ u v w, d u w ≤ d u v + d v w)
    (symmetric : ∀ u v,d u v = d v u)
    (translate : ∀ g u v,d (rawXor g u) (rawXor g v) = d u v)
    (closed : ∀ h b,IsClosed {g : Tape | d g h ≤ b})
    (centers : ℕ → Tape)
    (covers : ∀ g : ℕ → ℕ,∃ i,d (flatRowMask g) (centers i) ≤ radius) :
    ∃ n : ℕ,∀ u : Tape, ZeroOnRows n u → d u (fun _ => false) ≤ radius + radius := by
  let F (i : ℕ) : Set (ℕ → ℕ) := {g | d (flatRowMask g) (centers i) ≤ radius}
  have cF (i : ℕ) : IsClosed (F i) :=
    (closed (centers i) radius).preimage flatRowMask_continuous
  have allF : (⋃ i : ℕ,F i) = univ := by
    apply eq_univ_of_forall
    intro g
    exact mem_iUnion.mpr (covers g)
  obtain ⟨i,p,hp⟩ := nonempty_interior_of_iUnion_of_closed cF allF
  obtain ⟨_,⟨q,n,rfl⟩,hpC,csub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => ℕ)).exists_subset_of_mem_open
      hp isOpen_interior
  have hpF : d (flatRowMask p) (centers i) ≤ radius :=
    show p ∈ F i from interior_subset hp
  refine ⟨n,fun u hu => ?_⟩
  have hM (N : ℕ) : d (truncatePhysicalMask N u) (fun _ => false) ≤ radius + radius := by
    obtain ⟨e,eP,eG⟩ := reencode_tail_truncation p n N u hu
    have eC : e ∈ PiNat.cylinder q n := by
      apply PiNat.mem_cylinder_iff.mpr
      intro j hj
      exact (eP j hj).trans (PiNat.mem_cylinder_iff.mp hpC j hj)
    have eF : d (flatRowMask e) (centers i) ≤ radius :=
      show e ∈ F i from interior_subset (csub eC)
    have eCom : rawXor (flatRowMask p) (truncatePhysicalMask N u) = flatRowMask e := by
      rw [eG]
      funext k
      unfold rawXor
      cases flatRowMask p k <;> cases truncatePhysicalMask N u k <;> rfl
    have eZero : rawXor (flatRowMask p) (fun _ => false) = flatRowMask p := by
      funext k
      unfold rawXor
      cases flatRowMask p k <;> rfl
    rw [← translate (flatRowMask p) (truncatePhysicalMask N u) (fun _ => false),eCom,eZero]
    exact (triangle _ (centers i) _).trans
      (add_le_add eF (by rw [symmetric]; exact hpF))
  exact (closed (fun _ => false) (radius+radius)).mem_of_tendsto
    (truncatePhysicalMask_tendsto u) (Eventually.of_forall hM)

#print axioms uniform_physical_tail_of_closed_orbit_cover

end InvariantsUniversality.InvariantChoice.FiniteHead

namespace InvariantsUniversality.InvariantChoice.FiniteHead

open Set Function Filter MeasureTheory Topology
open scoped ENNReal Topology
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.ClassHitTests (rawXor rawXor_cont rawXor_translate_cont)
open InvariantsUniversality.Chapter8.UltrafilterRepresentation (fair_preimage_raw_flip_null)
open InvariantsUniversality.JPCube (fairHaar)

noncomputable def orbitalDisagreement (f : Tape → Tape) (g h : Tape) : ℝ≥0∞ :=
  fairHaar {x | f (rawXor g x) ≠ f (rawXor h x)}

private def freshXor (p : Tape × Tape) : Tape × Tape :=
  (p.1,rawXor p.1 p.2)

private theorem freshXor_measurable : Measurable freshXor :=
  measurable_fst.prodMk rawXor_cont.measurable

/-- Conditional translation of the independent raw coin sequence is
exactly fair, by the already verified Haar law and actual Fubini. -/
theorem freshXor_measurePreserving :
    MeasurePreserving freshXor (fairHaar.prod fairHaar) (fairHaar.prod fairHaar) := by
  refine ⟨freshXor_measurable,?_⟩
  ext s hs
  rw [Measure.map_apply freshXor_measurable hs,
    Measure.prod_apply (hs.preimage freshXor_measurable),Measure.prod_apply hs]
  apply lintegral_congr
  intro x
  change fairHaar (rawXor x ⁻¹' (Prod.mk x ⁻¹' s)) = fairHaar (Prod.mk x ⁻¹' s)
  exact fair_preimage_raw_flip_null x
    (hs.preimage (measurable_const.prodMk measurable_id)).nullMeasurableSet

private theorem rowTailMask_continuous (n : ℕ) : Continuous (rowTailMask n) := by
  apply continuous_pi
  intro k
  by_cases h : (Nat.unpair k).1 < n
  · simpa only [rowTailMask,h,ite_true] using
      (continuous_const : Continuous (fun _ : Tape => false))
  · simpa only [rowTailMask,h,ite_false] using
      (continuous_apply k : Continuous (fun t : Tape => t k))

private theorem rowTailMask_is_zeroOnRows (n : ℕ) (z : Tape) :
    ZeroOnRows n (rowTailMask n z) := fun _k h => ite_eq_left h

/-- A uniform closed-ball bound for real complementary masks yields a
positive collision with an independent fresh physical tail under the
same retained head. No abstract coupling convergence is an input. -/
theorem positivePhysicalCollision_of_uniform_tail_bound (n : ℕ) (f : Tape → Tape)
    (mf : Measurable f) {c : ℝ≥0∞} (small : c < 1)
    (bound : ∀ u : Tape,ZeroOnRows n u → orbitalDisagreement f u (fun _ => false) ≤ c) :
    0 < (fairHaar.prod fairHaar) {p : Tape × Tape | f (rowHeadSplice n p) = f p.1} := by
  let E : Set (Tape × Tape) := {p | f (rowHeadSplice n p) ≠ f p.1}
  have mE : MeasurableSet E :=
    (measurableSet_eq_fun (mf.comp (rowHeadSplice_continuous n).measurable) (mf.comp measurable_fst)).compl
  let D : Set (Tape × Tape) := {p | f (rawXor (rowTailMask n p.2) p.1) ≠ f p.1}
  have eqD : freshXor ⁻¹' E = D := by
    ext p
    change (f (rowHeadSplice n (p.1,rawXor p.1 p.2)) ≠ f p.1) ↔
      (f (rawXor (rowTailMask n p.2) p.1) ≠ f p.1)
    rw [rowHeadSplice_xor_fresh]
  have mD : MeasurableSet D := eqD ▸ mE.preimage freshXor_measurable
  have bad : (fairHaar.prod fairHaar) E ≤ c := by
    rw [← freshXor_measurePreserving.measure_preimage mE.nullMeasurableSet,eqD,
      Measure.prod_apply_symm mD]
    calc
      _ ≤ ∫⁻ _z : Tape, c ∂fairHaar := by
        apply lintegral_mono
        intro z
        have zero (x : Tape) : rawXor (fun _ => false) x = x := by
          funext k
          rfl
        change fairHaar {x : Tape | f (rawXor (rowTailMask n z) x) ≠ f x} ≤ c
        simpa only [orbitalDisagreement,zero] using bound _ (rowTailMask_is_zeroOnRows n z)
      _ = c := by rw [lintegral_const,measure_univ,mul_one]
  have eqC : {p : Tape × Tape | f (rowHeadSplice n p) = f p.1} = Eᶜ := by
    ext p
    simp [E]
  rw [eqC]
  apply pos_iff_ne_zero.mpr
  intro h
  exact (not_le_of_gt small) (((prob_compl_eq_zero_iff mE).mp h) ▸ bad)

#print axioms freshXor_measurePreserving
#print axioms positivePhysicalCollision_of_uniform_tail_bound

theorem orbitalDisagreement_symm (f : Tape → Tape) (g h : Tape) :
    orbitalDisagreement f g h = orbitalDisagreement f h g := by
  unfold orbitalDisagreement
  congr 1
  ext x
  exact ⟨Ne.symm,Ne.symm⟩

theorem orbitalDisagreement_triangle (f : Tape → Tape) (g h j : Tape) :
    orbitalDisagreement f g j ≤ orbitalDisagreement f g h + orbitalDisagreement f h j := by
  unfold orbitalDisagreement
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro x hx
  by_cases he : f (rawXor g x) = f (rawXor h x)
  · exact Or.inr fun hv => hx (he.trans hv)
  · exact Or.inl he

theorem rawXor_commuting_assoc (g h x : Tape) :
    rawXor (rawXor g h) x = rawXor h (rawXor g x) := by
  funext k
  unfold rawXor
  cases g k <;> cases h k <;> cases x k <;> rfl

theorem orbitalDisagreement_translate (f : Tape → Tape) (mf : Measurable f)
    (g u v : Tape) :
    orbitalDisagreement f (rawXor g u) (rawXor g v) = orbitalDisagreement f u v := by
  let B : Set Tape := {x | f (rawXor u x) ≠ f (rawXor v x)}
  have mB : MeasurableSet B := (measurableSet_eq_fun
    (mf.comp (rawXor_translate_cont u).measurable) (mf.comp (rawXor_translate_cont v).measurable)).compl
  have eq : {x | f (rawXor (rawXor g u) x) ≠ f (rawXor (rawXor g v) x)} =
      rawXor g ⁻¹' B := by
    ext x
    change (f (rawXor (rawXor g u) x) ≠ f (rawXor (rawXor g v) x)) ↔
      (f (rawXor u (rawXor g x)) ≠ f (rawXor v (rawXor g x)))
    rw [rawXor_commuting_assoc,rawXor_commuting_assoc]
  change fairHaar {x | f (rawXor (rawXor g u) x) ≠ f (rawXor (rawXor g v) x)} = fairHaar B
  rw [eq,fair_preimage_raw_flip_null g mB.nullMeasurableSet]

#print axioms orbitalDisagreement_translate

end InvariantsUniversality.InvariantChoice.FiniteHead

namespace InvariantsUniversality.InvariantChoice.FiniteHead

open Set Function Filter MeasureTheory
open scoped ENNReal
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.MissingMass (RawTapeDeterminacy)
open InvariantsUniversality.Chapter8.LocalSelection (MeasureSelectionGames)
open InvariantsUniversality.Chapter8.ClassHitTests (rawXor)
open InvariantsUniversality.Chapter8.UltrafilterRepresentation (finite_flip_zero_one)
open InvariantsUniversality.JPCube (fairHaar)

def FinitelySupportedMask (g : Tape) : Prop :=
  ∃ N : ℕ,∀ k ≥ N,g k = false

private theorem ae_of_fair_measure_one {s : Set Tape} (m : NullMeasurableSet s fairHaar)
    (one : fairHaar s = 1) : ∀ᵐ x ∂fairHaar,x ∈ s := by
  exact MeasureTheory.ae_iff.mpr (show fairHaar sᶜ = 0 by
    simpa only [one,tsub_self] using prob_compl_eq_one_sub₀ m)

/-- A single positive conditional collision suffices to capture the
arbitrary class-valued observation almost surely in the exact retained
head. The zero-one inputs are fully carried by the original actual
finite flip lemma and by raw-event measurability from ordinary games. -/
theorem captures_actual_head_of_positive_collision {Head Label : Type*}
    (ad : RawTapeDeterminacy) (games : ∀ R : Tape → Tape → Prop, MeasureSelectionGames R)
    (n : ℕ) (head : Tape → Head) (H : Tape → Label) (codeLabel : Tape → Label)
    (f : Tape → Tape) (mf : Measurable f) (correct : ∀ᵐ x ∂fairHaar, codeLabel (f x) = H x)
    (headSplice : ∀ x y,head (rowHeadSplice n (x,y)) = head x)
    (retained : ∀ x x',head x = head x' →
      ∀ y,H (rowHeadSplice n (x,y)) = H (rowHeadSplice n (x',y)))
    (tailFlip : ∀ x y g,FinitelySupportedMask g →
      H (rowHeadSplice n (x,rawXor g y)) = H (rowHeadSplice n (x,y)))
    (headFlip : ∀ x y g,FinitelySupportedMask g →
      H (rowHeadSplice n (rawXor g x,y)) = H (rowHeadSplice n (x,y)))
    (collision : 0 < (fairHaar.prod fairHaar) {p : Tape × Tape | f (rowHeadSplice n p) = f p.1}) :
    ∃ F : Head → Label, ∀ᵐ x ∂fairHaar,H x = F (head x) := by
  classical
  let E : Set (Tape × Tape) := {p | f (rowHeadSplice n p) = f p.1}
  have mE : MeasurableSet E :=
    measurableSet_eq_fun (mf.comp (rowHeadSplice_continuous n).measurable) (mf.comp measurable_fst)
  let good (x : Tape) : Prop := ∃ q : Label,∀ᵐ y ∂fairHaar,H (rowHeadSplice n (x,y)) = q
  let T : Set Tape := {x | 0 < fairHaar (Prod.mk x ⁻¹' E)}
  have pT : 0 < fairHaar T := by
    change 0 < (fairHaar.prod fairHaar) E at collision
    rw [Measure.prod_apply mE,lintegral_pos_iff_support (measurable_measure_prodMk_left mE)] at collision
    simpa only [T,Function.support,pos_iff_ne_zero] using collision
  have corrPair : ∀ᵐ p ∂fairHaar.prod fairHaar,
      codeLabel (f (rowHeadSplice n p)) = H (rowHeadSplice n p) := by
    have h := MeasureTheory.ae_of_ae_map (rowHeadSplice_preserves n).measurable.aemeasurable
      (show ∀ᵐ r ∂(fairHaar.prod fairHaar).map (rowHeadSplice n),codeLabel (f r) = H r from
        (rowHeadSplice_preserves n).map_eq.symm ▸ correct)
    exact h
  have corrRows := Measure.ae_ae_of_ae_prod corrPair
  have good_of_cond (x : Tape) (hx : x ∈ T)
      (hrow : ∀ᵐ y ∂fairHaar, codeLabel (f (rowHeadSplice n (x,y))) = H (rowHeadSplice n (x,y))) :
      good x := by
    let q := codeLabel (f x)
    let U : Set Tape := {y | H (rowHeadSplice n (x,y)) = q}
    have mU := actualRawEvent_nullMeasurable ad games U
    have inclusion : ∀ᵐ y ∂fairHaar,y ∈ Prod.mk x ⁻¹' E → y ∈ U := by
      filter_upwards [hrow] with y hy
      intro hz
      change f (rowHeadSplice n (x,y)) = f x at hz
      exact hy.symm.trans (congrArg codeLabel hz)
    have positive : 0 < fairHaar U := hx.trans_le (measure_mono_ae inclusion)
    have invU (g : Tape) (hg : FinitelySupportedMask g) : rawXor g ⁻¹' U = U := by
      ext y
      change (H (rowHeadSplice n (x,rawXor g y)) = q) ↔ (H (rowHeadSplice n (x,y)) = q)
      rw [tailFlip x y g hg]
    have one : fairHaar U = 1 := (finite_flip_zero_one U mU invU).resolve_left (ne_of_gt positive)
    exact ⟨q,ae_of_fair_measure_one mU one⟩
  have posGood : 0 < fairHaar {x : Tape | good x} := pT.trans_le
    (measure_mono_ae (by
      filter_upwards [corrRows] with x c
      exact fun hx => good_of_cond x hx c))
  have mGood := actualRawEvent_nullMeasurable ad games {x : Tape | good x}
  have invGood (g : Tape) (hg : FinitelySupportedMask g) :
      rawXor g ⁻¹' {x : Tape | good x} = {x : Tape | good x} := by
    ext x
    change (∃ q : Label,∀ᵐ y ∂fairHaar,H (rowHeadSplice n (rawXor g x,y)) = q) ↔
      (∃ q : Label,∀ᵐ y ∂fairHaar,H (rowHeadSplice n (x,y)) = q)
    simp only [headFlip x _ g hg]
  have great : ∀ᵐ x ∂fairHaar,good x :=
    ae_of_fair_measure_one mGood
      ((finite_flip_zero_one _ mGood invGood).resolve_left (ne_of_gt posGood))
  have witnessUniq (x : Tape) (p q : Label)
      (hp : ∀ᵐ y ∂fairHaar,H (rowHeadSplice n (x,y)) = p)
      (hq : ∀ᵐ y ∂fairHaar,H (rowHeadSplice n (x,y)) = q) : p = q := by
    obtain ⟨y,hy,hj⟩ := (hp.and hq).exists
    exact hy.symm.trans hj
  let avail (h : Head) (q : Label) : Prop :=
    ∃ x : Tape, head x = h ∧ ∀ᵐ y ∂fairHaar,H (rowHeadSplice n (x,y)) = q
  let F (h : Head) : Label :=
    if w : ∃ q,avail h q then w.choose else H (fun _ => false)
  have condFull : ∀ᵐ x ∂fairHaar,∀ᵐ y ∂fairHaar,
      H (rowHeadSplice n (x,y)) = F (head (rowHeadSplice n (x,y))) := by
    filter_upwards [great] with x hx
    obtain ⟨q,hq⟩ := hx
    have ex : ∃ p,avail (head x) p := ⟨q,x,rfl,hq⟩
    obtain ⟨x',eq,hr⟩ := ex.choose_spec
    have ht : ∀ᵐ y ∂fairHaar,H (rowHeadSplice n (x,y)) = ex.choose :=
      hr.mono fun y hy => (retained x x' eq.symm y).trans hy
    have eqF : F (head x) = q := (dite_eq_left ex).trans (witnessUniq x _ _ ht hq)
    filter_upwards [hq] with y hy
    rwa [headSplice,eqF]
  let S : Set Tape := {r | H r = F (head r)}
  have fullPair : ∀ᵐ p ∂fairHaar.prod fairHaar,rowHeadSplice n p ∈ S :=
    (actualPairEvent_ae_prod_iff ad games (rowHeadSplice n ⁻¹' S)).mpr condFull
  have mnS := actualRawEvent_nullMeasurable ad games S
  have compNull : (fairHaar.prod fairHaar) (rowHeadSplice n ⁻¹' Sᶜ) = 0 :=
    MeasureTheory.ae_iff.mp fullPair
  have noBad := ((rowHeadSplice_preserves n).measure_preimage mnS.compl).symm.trans compNull
  exact ⟨F,MeasureTheory.ae_iff.mpr noBad⟩

#print axioms captures_actual_head_of_positive_collision
end InvariantsUniversality.InvariantChoice.FiniteHead

namespace InvariantsUniversality.InvariantChoice.FiniteHead

open Set Function Filter MeasureTheory Topology
open scoped ENNReal Topology symmDiff
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.ClassHitTests (rawXor rawXor_translate_cont)
open InvariantsUniversality.JPCube (fairHaar)

def prefixOrbitalMismatch (f : Tape → Tape) (n : ℕ) (g h : Tape) : Set Tape :=
  {x | ∃ i : Fin n,f (rawXor g x) i ≠ f (rawXor h x) i}

theorem prefixOrbitalMismatch_measurable (f : Tape → Tape) (mf : Measurable f)
    (n : ℕ) (g h : Tape) : MeasurableSet (prefixOrbitalMismatch f n g h) := by
  rw [show prefixOrbitalMismatch f n g h =
    ⋃ i : Fin n,{x | f (rawXor g x) i ≠ f (rawXor h x) i} by
    ext x
    simp only [prefixOrbitalMismatch,mem_ofPred_eq,mem_iUnion]]
  exact MeasurableSet.iUnion fun i => (measurableSet_eq_fun
    ((measurable_pi_apply i.val).comp (mf.comp (rawXor_translate_cont g).measurable))
    ((measurable_pi_apply i.val).comp (mf.comp (rawXor_translate_cont h).measurable))).compl

/-- Orbital disagreement is the monotone supremum of genuine finite
output-prefix mismatches. -/
theorem orbitalDisagreement_eq_iSup (f : Tape → Tape) (g h : Tape) :
    orbitalDisagreement f g h = ⨆ n : ℕ,fairHaar (prefixOrbitalMismatch f n g h) := by
  have mono : Monotone (fun n : ℕ => prefixOrbitalMismatch f n g h) := by
    intro m n le x hx
    obtain ⟨i,hi⟩ := hx
    exact ⟨i.castLE le,hi⟩
  unfold orbitalDisagreement
  rw [← mono.measure_iUnion]
  congr 1
  ext x
  constructor
  · intro hn
    by_contra no
    apply hn
    funext k
    by_contra different
    exact no (mem_iUnion.mpr ⟨k+1,⟨⟨k,Nat.lt_succ_self k⟩,different⟩⟩)
  · intro yes eq
    obtain ⟨n,i,hi⟩ := mem_iUnion.mp yes
    exact hi (congrFun eq i.val)

private theorem prefixMismatch_symmDiff_subset (f : Tape → Tape) (n : ℕ) (g g₀ h : Tape) :
    prefixOrbitalMismatch f n g h ∆ prefixOrbitalMismatch f n g₀ h ⊆
      ⋃ i : Fin n, ((rawXor g ⁻¹' {x | f x i = true}) ∆
        (rawXor g₀ ⁻¹' {x | f x i = true})) := by
  intro x hx
  by_contra absent
  have bit (i : Fin n) : f (rawXor g x) i = f (rawXor g₀ x) i := by
    have no := fun hhit => absent (mem_iUnion.mpr ⟨i,hhit⟩)
    revert no
    cases hg : f (rawXor g x) i <;> cases h₀ : f (rawXor g₀ x) i <;>
      simp [symmDiff_def,hg,h₀]
  have same : x ∈ prefixOrbitalMismatch f n g h ↔ x ∈ prefixOrbitalMismatch f n g₀ h :=
    exists_congr fun i => by rw [bit i]
  exact (show x ∉ prefixOrbitalMismatch f n g h ∆ prefixOrbitalMismatch f n g₀ h by
    simp [symmDiff_def,same]) hx

theorem prefixOrbitalMismatch_measureReal_continuous (f : Tape → Tape) (mf : Measurable f)
    (n : ℕ) (h : Tape) :
    Continuous fun g : Tape => fairHaar.real (prefixOrbitalMismatch f n g h) := by
  apply continuous_iff_continuousAt.mpr
  intro g₀
  apply Metric.continuousAt_iff'.mpr
  intro ε εpos
  let δ : ℝ := ε / (4 * ((n : ℝ) + 1))
  have dp : 0 < δ := div_pos εpos (by positivity)
  let U (i : Fin n) : Set Tape := {x | f x i = true}
  have mU (i : Fin n) : MeasurableSet (U i) :=
    ((measurable_pi_apply i.val).comp mf) (measurableSet_singleton true)
  choose K bounds using fun i => fair_xor_preimage_uniform_symmDiff (mU i) dp
  let N := Finset.univ.sup K
  have basic : PiNat.cylinder g₀ N ∈ 𝓝 g₀ :=
    (PiNat.isOpen_cylinder (fun _ : ℕ => Bool) g₀ N).mem_nhds (fun _ _ => rfl)
  filter_upwards [basic] with g hg
  have hbit (i : Fin n) :
      fairHaar ((rawXor g ⁻¹' U i) ∆ (rawXor g₀ ⁻¹' U i)) ≤
        ENNReal.ofReal δ + ENNReal.ofReal δ :=
    bounds i g g₀ (fun k hk => PiNat.mem_cylinder_iff.mp hg k
      (lt_of_lt_of_le hk (Finset.le_sup (Finset.mem_univ i))))
  let E := prefixOrbitalMismatch f n g h
  let E₀ := prefixOrbitalMismatch f n g₀ h
  have lim : fairHaar (E ∆ E₀) ≤ (n : ℝ≥0∞) * (ENNReal.ofReal δ + ENNReal.ofReal δ) := calc
    _ ≤ fairHaar (⋃ i : Fin n,((rawXor g ⁻¹' U i) ∆ (rawXor g₀ ⁻¹' U i))) :=
      measure_mono (prefixMismatch_symmDiff_subset f n g g₀ h)
    _ ≤ ∑ i : Fin n,fairHaar ((rawXor g ⁻¹' U i) ∆ (rawXor g₀ ⁻¹' U i)) :=
      measure_iUnion_fintype_le fairHaar _
    _ ≤ ∑ _i : Fin n,(ENNReal.ofReal δ + ENNReal.ofReal δ) := Finset.sum_le_sum fun i _ => hbit i
    _ = _ := by simp [nsmul_eq_mul,mul_add]
  have limR : fairHaar.real (E ∆ E₀) ≤ (n : ℝ) * (δ+δ) := by
    have hfin : (n : ℝ≥0∞) * (ENNReal.ofReal δ + ENNReal.ofReal δ) ≠ ∞ := by finiteness
    have m := ENNReal.toReal_mono hfin lim
    simpa only [Measure.real,ENNReal.toReal_mul,ENNReal.toReal_natCast,
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal dp.le] using m
  have small : (n : ℝ) * (δ+δ) < ε := by
    dsimp [δ]
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hnp : (0 : ℝ) < 4 * ((n : ℝ)+1) := by positivity
    field_simp
    nlinarith
  rw [Real.dist_eq]
  exact ((abs_measureReal_sub_le_measureReal_symmDiff
    (prefixOrbitalMismatch_measurable f mf n g h).nullMeasurableSet
    (prefixOrbitalMismatch_measurable f mf n g₀ h).nullMeasurableSet).trans limR).trans_lt small

theorem orbitalDisagreement_closed_sublevel (f : Tape → Tape) (mf : Measurable f)
    (h : Tape) (c : ℝ≥0∞) :
    IsClosed {g : Tape | orbitalDisagreement f g h ≤ c} := by
  by_cases hc : c = ∞
  · subst c
    simpa only [le_top,ofPred_true] using (isClosed_univ : IsClosed (univ : Set Tape))
  have eq : {g : Tape | orbitalDisagreement f g h ≤ c} =
      ⋂ n : ℕ,{g : Tape | fairHaar.real (prefixOrbitalMismatch f n g h) ≤ c.toReal} := by
    ext g
    simp only [mem_ofPred_eq,mem_iInter,orbitalDisagreement_eq_iSup,iSup_le_iff]
    exact forall_congr' (fun n => (ENNReal.toReal_le_toReal
      (measure_ne_top _ _) hc).symm)
  rw [eq]
  exact isClosed_iInter fun n => isClosed_le
    (prefixOrbitalMismatch_measureReal_continuous f mf n h) continuous_const

#print axioms orbitalDisagreement_eq_iSup
#print axioms orbitalDisagreement_closed_sublevel
end InvariantsUniversality.InvariantChoice.FiniteHead

namespace InvariantsUniversality.InvariantChoice.FiniteHead

open Set Function Filter MeasureTheory
open scoped ENNReal Topology symmDiff
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.UltrafilterRepresentation (wordExtension)
open InvariantsUniversality.JPCube (fairHaar)

/-- Countable bank of finite input, finite output tables on raw tapes. -/
abbrev FiniteIndexTable := Σ k : ℕ, Σ m : ℕ, (Fin k → Bool) → Fin (m+1)

def FiniteIndexTable.run (T : FiniteIndexTable) (x : Tape) : ℕ :=
  (T.2.2 (fun i : Fin T.1 => x i)).val

/-- Every measurable raw natural-valued index admits a finite-read
finite-output approximation in the metric of probability of inequality. -/
theorem measurable_index_approximated_by_finite_table {f : Tape → ℕ} (mf : Measurable f)
    {ε : ℝ} (hp : 0 < ε) :
    ∃ T : FiniteIndexTable,fairHaar {x | T.run x ≠ f x} ≤ ENNReal.ofReal ε := by
  classical
  let bad (n : ℕ) : Set Tape := {x | n ≤ f x}
  have mBad (n : ℕ) : MeasurableSet (bad n) :=
    mf (measurableSet_Ici : MeasurableSet (Ici n))
  have tail : ∃ n, fairHaar (bad n) < ENNReal.ofReal (ε/2) := by
    have anti : Antitone bad := fun _ _ h _ hx => h.trans hx
    have empty : (⋂ n : ℕ,bad n) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have impossible := mem_iInter.mp hx (f x + 1)
      exact (Nat.not_succ_le_self (f x)) impossible
    have eq := anti.measure_iInter (μ := fairHaar) (fun n => (mBad n).nullMeasurableSet)
      ⟨0,measure_ne_top _ _⟩
    rw [empty,measure_empty] at eq
    exact iInf_lt_iff.mp (eq ▸ ENNReal.ofReal_pos.mpr (by linarith))
  obtain ⟨m,smallTail⟩ := tail
  let δ : ℝ := (ε/2)/((m : ℝ)+1)
  have dp : 0 < δ := by dsimp [δ]; positivity
  let value (i : Fin m) : Set Tape := {x | f x = i.val}
  have mValue (i : Fin m) : MeasurableSet (value i) := mf (measurableSet_singleton _)
  choose K V tv close using fun i => finite_read_approximates_borel_event (mValue i) dp
  let k := Finset.univ.sup K
  let fits (w : Fin k → Bool) (i : Fin m) : Prop := wordExtension w ∈ V i
  let select (w : Fin k → Bool) : Fin (m+1) :=
    if h : ∃ i, fits w i then (h.choose : Fin m).castSucc else 0
  let T : FiniteIndexTable := ⟨k,m,select⟩
  have consistent (x : Tape) (i : Fin m) :
      fits (fun j : Fin k => x j) i ↔ x ∈ V i := by
    apply tv i
    intro j hj
    have b : j < k := lt_of_lt_of_le hj (Finset.le_sup (Finset.mem_univ i))
    simp [wordExtension,b]
  have sub : {x : Tape | T.run x ≠ f x} ⊆ bad m ∪ ⋃ i : Fin m,value i ∆ V i := by
    intro x hx
    by_contra notBad
    have low : f x < m := lt_of_not_ge (fun h => notBad (Or.inl h))
    have noErrors (i : Fin m) : x ∉ value i ∆ V i := fun h => notBad (Or.inr (mem_iUnion.mpr ⟨i,h⟩))
    have eqValues (i : Fin m) : x ∈ V i ↔ f x = i.val := by
      have no := noErrors i
      change x ∈ V i ↔ x ∈ value i
      by_cases hv : x ∈ V i <;> by_cases hu : x ∈ value i <;> simp_all [symmDiff_def]
    have e : ∃ i, fits (fun j : Fin k => x j) i :=
      ⟨⟨f x,low⟩,(consistent x _).mpr ((eqValues _).mpr rfl)⟩
    change (select (fun j : Fin k => x j)).val ≠ f x at hx
    apply hx
    rw [show select (fun j : Fin k => x j) = (e.choose : Fin m).castSucc from dite_eq_left e]
    exact ((eqValues _).mp ((consistent x _).mp e.choose_spec)).symm
  have eSum : fairHaar (⋃ i : Fin m,value i ∆ V i) ≤
      (m : ℝ≥0∞) * ENNReal.ofReal δ := calc
    _ ≤ ∑ i : Fin m, fairHaar (value i ∆ V i) := measure_iUnion_fintype_le fairHaar _
    _ ≤ ∑ _i : Fin m, ENNReal.ofReal δ := Finset.sum_le_sum fun i _ => (close i).le
    _ = _ := by simp [nsmul_eq_mul]
  have nBudget : (m : ℝ) * δ ≤ ε/2 := by
    calc
      _ ≤ ((m : ℝ)+1) * δ := mul_le_mul_of_nonneg_right (by linarith) dp.le
      _ = ε/2 := by
        rw [mul_comm]
        exact div_mul_cancel₀ _ (by positivity)
  have eBudget : (m : ℝ≥0∞) * ENNReal.ofReal δ ≤ ENNReal.ofReal (ε/2) := by
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
    exact ENNReal.ofReal_le_ofReal nBudget
  refine ⟨T,(measure_mono sub).trans ((measure_union_le _ _).trans ?_)⟩
  calc
    _ ≤ ENNReal.ofReal (ε/2) + ENNReal.ofReal (ε/2) :=
      add_le_add smallTail.le (eSum.trans eBudget)
    _ = _ := by rw [← ENNReal.ofReal_add (by linarith) (by linarith),add_halves]

#print axioms measurable_index_approximated_by_finite_table
end InvariantsUniversality.InvariantChoice.FiniteHead

namespace InvariantsUniversality.InvariantChoice.FiniteHead

open Set Function Filter MeasureTheory
open scoped ENNReal
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.ClassHitTests (rawXor rawXor_translate_cont)
open InvariantsUniversality.Chapter8.LocalSelection (firstIndex firstIndex_spec firstIndex_measurable)
open InvariantsUniversality.JPCube (fairHaar)

/-- A Borel enumeration of each orbit's common countable label set
provides a countable small-ball bank in the actual disagreement
metric. Its centers are actual row masks; not arbitrary approximant
outputs passed to the selector. -/
theorem covers_actual_orbit_by_countable_centers (f : Tape → Tape) (mf : Measurable f)
    (e : Tape → ℕ → Tape) (me : ∀ i,Measurable (fun x => e x i))
    (members : ∀ g : ℕ → ℕ, ∀ᵐ x ∂fairHaar,∃ i,f (rawXor (flatRowMask g) x) = e x i)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ centers : ℕ → Tape, ∀ g : ℕ → ℕ,∃ k,
      orbitalDisagreement f (flatRowMask g) (centers k) ≤ ENNReal.ofReal δ + ENNReal.ofReal δ := by
  classical
  let cond (g : ℕ → ℕ) (x : Tape) (i : ℕ) : Prop :=
    f (rawXor (flatRowMask g) x) = e x i
  let ix (g : ℕ → ℕ) : Tape → ℕ := firstIndex (cond g)
  have ixm (g : ℕ → ℕ) : Measurable (ix g) :=
    firstIndex_measurable (cond g) (fun i => measurableSet_eq_fun
      (mf.comp (rawXor_translate_cont _).measurable) (me i))
  have reads (g : ℕ → ℕ) : ∀ᵐ x ∂fairHaar,cond g x (ix g x) :=
    (members g).mono fun x h => firstIndex_spec (cond g) x h
  let fits (T : FiniteIndexTable) (g : ℕ → ℕ) : Prop :=
    fairHaar {x | T.run x ≠ ix g x} ≤ ENNReal.ofReal δ
  let pick (T : FiniteIndexTable) : ℕ → ℕ :=
    if h : ∃ g,fits T g then h.choose else fun _ => 0
  let defaultT : FiniteIndexTable := ⟨0,0,fun _ => 0⟩
  obtain ⟨enumerate,eqEnum⟩ :=
    (Set.countable_univ : (univ : Set FiniteIndexTable).Countable).exists_eq_range
      ⟨defaultT,mem_univ _⟩
  let centers (k : ℕ) : Tape := flatRowMask (pick (enumerate k))
  refine ⟨centers,fun g => ?_⟩
  obtain ⟨T,ok⟩ := measurable_index_approximated_by_finite_table (ixm g) hδ
  obtain ⟨k,rfl⟩ : ∃ k,enumerate k = T := (show T ∈ range enumerate by rw [← eqEnum]; exact mem_univ _)
  let r := pick (enumerate k)
  have w : ∃ g,fits (enumerate k) g := ⟨g,ok⟩
  have hfit : fits (enumerate k) r := by
    change fits (enumerate k) (if h : ∃ j,fits (enumerate k) j then h.choose else fun _ => 0)
    rw [dite_eq_left w]
    exact w.choose_spec
  have sd : ∀ᵐ x ∂fairHaar,
      f (rawXor (flatRowMask g) x) ≠ f (rawXor (flatRowMask r) x) →
        x ∈ {x | (enumerate k).run x ≠ ix g x} ∪ {x | (enumerate k).run x ≠ ix r x} := by
    filter_upwards [reads g, reads r] with x hg hr
    intro neq
    by_cases e₁ : (enumerate k).run x = ix g x
    · right
      intro e₂
      apply neq
      funext n
      exact congrFun (hg.trans ((congrArg (e x) (e₁.symm.trans e₂)).trans hr.symm)) n
    · exact Or.inl e₁
  refine ⟨k,?_⟩
  change orbitalDisagreement f (flatRowMask g) (flatRowMask r) ≤
    ENNReal.ofReal δ+ENNReal.ofReal δ
  unfold orbitalDisagreement
  exact (measure_mono_ae sd).trans ((measure_union_le _ _).trans (add_le_add ok hfit))

#print axioms covers_actual_orbit_by_countable_centers
end InvariantsUniversality.InvariantChoice.FiniteHead

namespace InvariantsUniversality.InvariantChoice.FiniteHead

open Set Function Filter MeasureTheory
open scoped ENNReal
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.MissingMass (RawTapeDeterminacy)
open InvariantsUniversality.Chapter8.LocalSelection (MeasureSelectionGames local_selection_measure)
open InvariantsUniversality.Chapter8.ClassHitTests (rawXor rawXor_translate_cont)
open InvariantsUniversality.JPCube (fairHaar)

private abbrev physicalJoin := InvariantsUniversality.Chapter8.MissingMass.join

def physicalReadRow (x : Tape) (i : ℕ) : Tape :=
  fun j => x (Nat.pair i j)

def physicalFlattenRows (u : ℕ → Tape) : Tape :=
  fun k => u (Nat.unpair k).1 (Nat.unpair k).2

theorem physicalReadRow_flatten (u : ℕ → Tape) (i : ℕ) :
    physicalReadRow (physicalFlattenRows u) i = u i := by
  funext j
  simp [physicalReadRow,physicalFlattenRows,Nat.unpair_pair]

theorem physicalReadRow_measurable (i : ℕ) : Measurable (fun x => physicalReadRow x i) :=
  Measurable.of_eval (fun j => measurable_pi_apply (Nat.pair i j))

def rowwiseFiniteMask (g : Tape) : Prop :=
  ∀ i : ℕ,FinitelySupportedMask (physicalReadRow g i)

theorem rowwiseFiniteMask_of_finitelySupported {g : Tape} (h : FinitelySupportedMask g) :
    rowwiseFiniteMask g := by
  obtain ⟨n,hn⟩ := h
  exact fun i => ⟨n,fun j hj => hn _ (hj.trans (Nat.right_le_pair i j))⟩

theorem rowwiseFiniteMask_flatRowMask (g : ℕ → ℕ) : rowwiseFiniteMask (flatRowMask g) := by
  intro i
  obtain ⟨n,hn⟩ := (decodeRowMask (g i)).finite_toSet.bddAbove
  refine ⟨n+1,fun j hj => ?_⟩
  change flatRowMask g (Nat.pair i j) = false
  rw [flatRowMask_pair]
  apply decide_eq_false
  intro m
  have hl : j ≤ n := hn m
  omega

theorem physicalReadRow_xor (g x : Tape) (i : ℕ) :
    physicalReadRow (rawXor g x) i = rawXor (physicalReadRow g i) (physicalReadRow x i) := rfl

theorem joined_actual_row_xor (a v g : Tape) :
    physicalJoin (a,rawXor g v) = rawXor (physicalJoin ((fun _ => false),g)) (physicalJoin (a,v)) := by
  funext k
  by_cases h : k%2=0 <;>
    simp [physicalJoin,InvariantsUniversality.Chapter8.MissingMass.join,rawXor,h]

theorem join_zero_finitelySupported {g : Tape} (hg : FinitelySupportedMask g) :
    FinitelySupportedMask (physicalJoin ((fun _ => false),g)) := by
  obtain ⟨m,hm⟩ := hg
  refine ⟨2*m,fun k hk => ?_⟩
  by_cases h : k%2=0
  · simp [physicalJoin,InvariantsUniversality.Chapter8.MissingMass.join,h]
  · have hm' : m ≤ k/2 := by omega
    simp [physicalJoin,InvariantsUniversality.Chapter8.MissingMass.join,h,hm (k/2) hm']

def translatedDegreeArray {D : Type*} (d : Tape → D) (a : ℕ → Tape)
    (x : Tape) (i : ℕ) : D :=
  d (physicalJoin (a i,physicalReadRow x i))

theorem translatedDegreeArray_invariant {D : Type*} (d : Tape → D)
    (dInv : ∀ x g,FinitelySupportedMask g → d (rawXor g x) = d x)
    (a : ℕ → Tape) (x g : Tape) (hg : rowwiseFiniteMask g) :
    translatedDegreeArray d a (rawXor g x) = translatedDegreeArray d a x := by
  funext i
  unfold translatedDegreeArray
  rw [physicalReadRow_xor,joined_actual_row_xor]
  exact dInv _ _ (join_zero_finitelySupported (hg i))

theorem rowHeadSplice_read_left (n : ℕ) (x y : Tape) {i : ℕ} (hi : i<n) :
    physicalReadRow (rowHeadSplice n (x,y)) i = physicalReadRow x i := by
  funext j
  simp [physicalReadRow,rowHeadSplice,Nat.unpair_pair,hi]

theorem rowHeadSplice_read_right (n : ℕ) (x y : Tape) {i : ℕ} (hi : ¬i<n) :
    physicalReadRow (rowHeadSplice n (x,y)) i = physicalReadRow y i := by
  funext j
  simp [physicalReadRow,rowHeadSplice,Nat.unpair_pair,hi]

/-- Raw-code stage of the printed arbitrary-quotient statement,
isolating only verifiable interfaces to the actual degree and ordinary
AD declarations. These two interfaces are discharged by the final
pinned-source §8.3.1 adapter, not new premises in the printed theorem. -/
theorem finite_head_of_row_flip_degree_and_choice {D Y : Type*}
    (ad : RawTapeDeterminacy) (games : ∀ R : Tape → Tape → Prop,MeasureSelectionGames R)
    (d : Tape → D) (dInv : ∀ x g,FinitelySupportedMask g → d (rawXor g x) = d x)
    (Q : Tape → Y) (onto : Surjective Q) (count : ∀ y : Y,{x : Tape | Q x = y}.Countable)
    (a : ℕ → Tape) (H : (ℕ → D) → Y) :
    ∃ n : ℕ,∃ F : (Fin n → D) → Y,∀ᵐ x ∂fairHaar,
      H (translatedDegreeArray d a x) = F (fun i : Fin n => translatedDegreeArray d a x i) := by
  let obs (x : Tape) := H (translatedDegreeArray d a x)
  let R (x w : Tape) : Prop := range (physicalReadRow w) = {y : Tape | Q y = obs x}
  have total : ∀ x,∃ w,R x w := by
    intro x
    obtain ⟨y,hy⟩ := onto (obs x)
    obtain ⟨e,he⟩ := (count (obs x)).exists_eq_range ⟨y,hy⟩
    refine ⟨physicalFlattenRows e,?_⟩
    unfold R
    rw [show physicalReadRow (physicalFlattenRows e) = e from funext (physicalReadRow_flatten e)]
    exact he.symm
  obtain ⟨code,mCode,goodCode⟩ := local_selection_measure ad R total (games R)
  let e (x : Tape) (i : ℕ) := physicalReadRow (code x) i
  let f (x : Tape) := e x 0
  have mE (i : ℕ) : Measurable (fun x => e x i) := (physicalReadRow_measurable i).comp mCode
  have mf : Measurable f := mE 0
  have good (x : Tape) (ok : R x (code x)) (i : ℕ) : Q (e x i) = obs x := by
    have wet : e x i ∈ range (physicalReadRow (code x)) := ⟨i,rfl⟩
    rwa [show range (physicalReadRow (code x)) = {y : Tape | Q y = obs x} from ok] at wet
  have gPres (g : Tape) : MeasurePreserving (rawXor g) fairHaar fairHaar :=
    ⟨(rawXor_translate_cont g).measurable,InvariantsUniversality.JPCube.fairHaar_translate g⟩
  have member (g : ℕ → ℕ) : ∀ᵐ x ∂fairHaar,∃ i,f (rawXor (flatRowMask g) x) = e x i := by
    have shifted := MeasureTheory.ae_of_ae_map (gPres (flatRowMask g)).measurable.aemeasurable
      (show ∀ᵐ x ∂fairHaar.map (rawXor (flatRowMask g)), R x (code x) from
        (gPres (flatRowMask g)).map_eq.symm ▸ goodCode)
    filter_upwards [goodCode,shifted] with x hx hg
    have qEq := good _ hg 0
    have orbit : obs (rawXor (flatRowMask g) x) = obs x := congrArg H
      (translatedDegreeArray_invariant d dInv a x _ (rowwiseFiniteMask_flatRowMask g))
    have mem : f (rawXor (flatRowMask g) x) ∈ range (physicalReadRow (code x)) := by
      rw [show range (physicalReadRow (code x)) = {y : Tape | Q y = obs x} from hx]
      exact qEq.trans orbit
    obtain ⟨i,hi⟩ := mem
    exact ⟨i,hi.symm⟩
  let r := ENNReal.ofReal (1/8:ℝ) + ENNReal.ofReal (1/8:ℝ)
  obtain ⟨centers,cover⟩ := covers_actual_orbit_by_countable_centers f mf e mE member
    (show (0:ℝ)<1/8 by norm_num)
  obtain ⟨n,uniform⟩ := uniform_physical_tail_of_closed_orbit_cover (orbitalDisagreement f) r
    (orbitalDisagreement_triangle f) (orbitalDisagreement_symm f) (orbitalDisagreement_translate f mf)
    (orbitalDisagreement_closed_sublevel f mf) centers cover
  have er : r = ENNReal.ofReal (1/4 : ℝ) := by
    dsimp [r]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    congr 1
    norm_num
  have rsmall : r+r < 1 := by
    rw [er,← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_lt_ofReal_iff (show (0:ℝ)<1 by norm_num)).mpr
        (show (1/4:ℝ)+1/4 < 1 by norm_num)
  have coll := positivePhysicalCollision_of_uniform_tail_bound n f mf rsmall uniform
  let head (x : Tape) (i : Fin n) := translatedDegreeArray d a x i
  have spLeft (x y : Tape) : head (rowHeadSplice n (x,y)) = head x := by
    funext i
    simp only [head,translatedDegreeArray,rowHeadSplice_read_left n x y i.isLt]
  have spRight (x x' : Tape) (hh : head x = head x') (y : Tape) :
      obs (rowHeadSplice n (x,y)) = obs (rowHeadSplice n (x',y)) := by
    apply congrArg H
    funext i
    by_cases hi : i<n
    · exact (congrFun (spLeft x y) ⟨i,hi⟩).trans
        ((congrFun hh ⟨i,hi⟩).trans (congrFun (spLeft x' y) ⟨i,hi⟩).symm)
    · simp [translatedDegreeArray,rowHeadSplice_read_right n x y hi,rowHeadSplice_read_right n x' y hi]
  have hFlip (x y g : Tape) (hf : FinitelySupportedMask g) :
      obs (rowHeadSplice n (rawXor g x,y)) = obs (rowHeadSplice n (x,y)) := by
    apply spRight
    exact congrArg (fun a' : ℕ → D => fun i : Fin n => a' i)
      (translatedDegreeArray_invariant d dInv a x g (rowwiseFiniteMask_of_finitelySupported hf))
  have tFlip (x y g : Tape) (hf : FinitelySupportedMask g) :
      obs (rowHeadSplice n (x,rawXor g y)) = obs (rowHeadSplice n (x,y)) := by
    apply congrArg H
    funext i
    by_cases hi : i<n
    · exact (congrFun (spLeft x (rawXor g y)) ⟨i,hi⟩).trans
        (congrFun (spLeft x y) ⟨i,hi⟩).symm
    · calc
        translatedDegreeArray d a (rowHeadSplice n (x,rawXor g y)) i =
            translatedDegreeArray d a (rawXor g y) i :=
          congrArg (fun r => d (physicalJoin (a i,r))) (rowHeadSplice_read_right n x (rawXor g y) hi)
        _ = translatedDegreeArray d a y i := congrFun
          (translatedDegreeArray_invariant d dInv a y g (rowwiseFiniteMask_of_finitelySupported hf)) i
        _ = translatedDegreeArray d a (rowHeadSplice n (x,y)) i :=
          (congrArg (fun r => d (physicalJoin (a i,r))) (rowHeadSplice_read_right n x y hi)).symm
  obtain ⟨F,hF⟩ := captures_actual_head_of_positive_collision ad games n head obs Q f mf
    (goodCode.mono fun x hx => good x hx 0) spLeft spRight tFlip hFlip coll
  exact ⟨n,F,hF⟩

#print axioms finite_head_of_row_flip_degree_and_choice
end InvariantsUniversality.InvariantChoice.FiniteHead

namespace InvariantsUniversality.InvariantChoice.FiniteHead

open Set Function Filter MeasureTheory
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.ClassHitTests (rawXor rawXor_translate_cont)
open InvariantsUniversality.JPCube (fairHaar)

noncomputable def originalFairRowProduct : Measure (ℕ → Tape) :=
  Measure.infinitePi (fun _ : ℕ => fairHaar)

instance : IsProbabilityMeasure originalFairRowProduct := by
  unfold originalFairRowProduct
  infer_instance

theorem physicalFlattenRows_measurable : Measurable physicalFlattenRows := by
  apply Measurable.of_eval
  intro k
  exact (measurable_pi_apply (Nat.unpair k).2).comp (measurable_pi_apply (Nat.unpair k).1)

/-- Row flattening sends the original countable product of fair-coin
rows exactly to the original flat fair tape. No independent-row
compatibility premise is added. -/
theorem originalFairRows_flatten_preserves :
    MeasurePreserving physicalFlattenRows originalFairRowProduct fairHaar := by
  let μ := originalFairRowProduct.map physicalFlattenRows
  let : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  refine ⟨physicalFlattenRows_measurable,?_⟩
  change μ = fairHaar
  apply finite_flip_probability_eq_fairHaar μ
  intro g _
  let shift (u : ℕ → Tape) (i : ℕ) : Tape := rawXor (physicalReadRow g i) (u i)
  have mShift : Measurable shift := Measurable.of_eval fun i =>
    (rawXor_translate_cont (physicalReadRow g i)).measurable.comp (measurable_pi_apply i)
  have pShift : originalFairRowProduct.map shift = originalFairRowProduct := by
    unfold originalFairRowProduct
    rw [show (Measure.infinitePi fun _ : ℕ => fairHaar).map shift =
      Measure.infinitePi (fun i : ℕ => fairHaar.map (rawXor (physicalReadRow g i))) from
        Measure.infinitePi_map_pi _ (fun i => (rawXor_translate_cont (physicalReadRow g i)).measurable)]
    congr 1
    funext i
    exact InvariantsUniversality.JPCube.fairHaar_translate (physicalReadRow g i)
  have move : rawXor g ∘ physicalFlattenRows = physicalFlattenRows ∘ shift := by
    funext p k
    have ka : Nat.pair (Nat.unpair k).1 (Nat.unpair k).2 = k := Nat.pair_unpair k
    simp only [Function.comp_apply,physicalFlattenRows,shift,physicalReadRow,rawXor,ka]
  calc
    μ.map (rawXor g) = originalFairRowProduct.map (rawXor g ∘ physicalFlattenRows) :=
      Measure.map_map (rawXor_translate_cont g).measurable physicalFlattenRows_measurable
    _ = originalFairRowProduct.map (physicalFlattenRows ∘ shift) := by rw [move]
    _ = μ := by rw [← Measure.map_map physicalFlattenRows_measurable mShift,pShift]

#print axioms originalFairRows_flatten_preserves
end InvariantsUniversality.InvariantChoice.FiniteHead

namespace InvariantsUniversality.InvariantChoice.FiniteHead

open Set Function Filter MeasureTheory
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
  (ActualDegrees actualDegree actual_degree_finite_flip)
open InvariantsUniversality.Chapter8.OrdinaryAD
  (FullHistoryNaturalAD chapter8_game_instances_of_fullHistoryAD)
open InvariantsUniversality.JPCube (fairHaar)

/-- Printed §8.7.1. Arbitrary countable-class real quotient and arbitrary
map of the true independent joined Turing degree array. The retained
coordinates are genuinely initial entire degree coordinates. -/
theorem raw_finite_support_from_actual_ordinary_AD (AD : FullHistoryNaturalAD) (S : Setoid Tape)
    (hc : ∀ x : Tape,{y | S x y}.Countable) (a : ℕ → Tape)
    (H : (ℕ → ActualDegrees) → Quotient S) :
    ∃ n : ℕ,∃ F : (Fin n → ActualDegrees) → Quotient S,∀ᵐ x ∂fairHaar,
      H (translatedDegreeArray (fun r => (actualDegree r : ActualDegrees)) a x) =
      F (fun i : Fin n => translatedDegreeArray
        (fun r => (actualDegree r : ActualDegrees)) a x i) := by
  obtain ⟨ad,games⟩ := chapter8_game_instances_of_fullHistoryAD AD
  have qCount (q : Quotient S) : {r : Tape | Quotient.mk S r = q}.Countable := by
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective q
    exact (hc x).mono (fun _ h => S.iseqv.symm (Quotient.exact h))
  exact finite_head_of_row_flip_degree_and_choice ad games
    (fun r => (actualDegree r : ActualDegrees))
    (fun x g hg => actual_degree_finite_flip x g hg)
    (Quotient.mk S) Quotient.mk_surjective qCount a H



/-- Printed §8.7.1 in its original row probability space. Independent
rows have the true countable product law of fair Haar. Each output
coordinate is the actual Turing degree of the original even/odd join
with its prescribed base, and the retained tuple is an initial head. -/
theorem printed_finite_support_8_7_1 (AD : FullHistoryNaturalAD) (S : Setoid Tape)
    (hc : ∀ x : Tape,{y | S x y}.Countable) (a : ℕ → Tape)
    (H : (ℕ → ActualDegrees) → Quotient S) :
    ∃ n : ℕ,∃ F : (Fin n → ActualDegrees) → Quotient S,∀ᵐ z ∂originalFairRowProduct,
      H (fun i => actualDegree (InvariantsUniversality.Chapter8.MissingMass.join (a i,z i))) =
      F (fun i : Fin n => actualDegree (InvariantsUniversality.Chapter8.MissingMass.join (a i,z i))) := by
  obtain ⟨n,F,law⟩ := raw_finite_support_from_actual_ordinary_AD AD S hc a H
  let P (x : Tape) : Prop :=
    H (translatedDegreeArray (fun r => (actualDegree r : ActualDegrees)) a x) =
      F (fun i : Fin n => translatedDegreeArray
        (fun r => (actualDegree r : ActualDegrees)) a x i)
  have push : ∀ᵐ x ∂originalFairRowProduct.map physicalFlattenRows,P x :=
    originalFairRows_flatten_preserves.map_eq.symm ▸ law
  have original : ∀ᵐ z ∂originalFairRowProduct,P (physicalFlattenRows z) :=
    MeasureTheory.ae_of_ae_map physicalFlattenRows_measurable.aemeasurable push
  refine ⟨n,F,original.mono fun z hz => ?_⟩
  let row : ℕ → ActualDegrees := fun i =>
    actualDegree (InvariantsUniversality.Chapter8.MissingMass.join (a i,z i))
  let flat : ℕ → ActualDegrees :=
    translatedDegreeArray (fun r => (actualDegree r : ActualDegrees)) a (physicalFlattenRows z)
  have arrEq : flat = row := by
    funext i
    exact congrArg (fun w : Tape => (actualDegree
      (InvariantsUniversality.Chapter8.MissingMass.join (a i,w)) : ActualDegrees))
      (physicalReadRow_flatten z i)
  have headEq : (fun i : Fin n => flat i) = (fun i : Fin n => row i) :=
    funext fun i => congrFun arrEq i.val
  have exactFlat : H flat = F (fun i : Fin n => flat i) := hz
  exact (congrArg H arrEq).symm.trans (exactFlat.trans (congrArg F headEq))

#print axioms printed_finite_support_8_7_1

end InvariantsUniversality.InvariantChoice.FiniteHead
