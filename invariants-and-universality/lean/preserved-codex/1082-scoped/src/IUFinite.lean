import IUTrace
import IU1071Corrected

/-!
# Finite Borel calculations on the reals of one actual extension

A Boolean function on pairs of internal reals represents a subset of the
internal square. A transition on these subsets is available only if its
restriction to the internal power set has a graph in the same model.
This lets us use elementary iteration of a single internal function.

The external enumeration of the ground codes never occurs as a parameter of
the iteration. Each cell of a finite prefix table uses just its own code.
-/

noncomputable section
namespace IU1082
open IUActualGroundForcing ZFSet IU1071Corrected
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open scoped Classical

open Square

/-- Explicit extension-side instances of the finite fragment. The first
group concerns ordinary Borel recursion and elementary operations on streams.
The second group concerns separation, inverse images, finite Boolean operations
and recursion on ω. All graphs mentioned here are actual ZF sets. -/
structure FiniteFragment (E : ZFSet.{0}) : Prop where
  base : GroundBase E
  traces : TraceFragment E
  prepend : ∀ b : Bool, Internal E (fun x n => if n = 0 then b else x (n-1))
  zeros : Internal E (fun _ _ => false)
  drop : ∀ (j k : ℕ) (b : Bool), Internal E (fun x n =>
    x ((if h : ∃ i, x (i+j) = b then Nat.find h else 0) + k + n))
  comp : ∀ {f g}, Internal E f → Internal E g → Internal E (f ∘ g)
  branch : ∀ (j : ℕ) (b : Bool) {f g}, Internal E f → Internal E g →
    Internal E (fun x => if ∃ k, x (k+j) = b then f x else g x)
  test : ∀ (j : ℕ) {f g}, Internal E f → Internal E g →
    Internal E (fun x => if x j then f x else g x)
  cylinder : ∀ (i j : ℕ) (v : Bool → Bool → Bool),
    subset (fun p : Points E => v (p.1.val i) (p.2.val j)) ∈ E
  inverseImage : ∀ {f} (h : Internal E f), Operator E (fun A => A ∘ lift h)
  constant : ∀ b : Bool, Operator E (fun _ _ => b)
  choose : ∀ {F G H}, Operator E F → Operator E G → Operator E H →
    Operator E (fun A p => if F A p then G A p else H A p)
  recursion : ∀ R ∈ E,
    (∀ x y z, pair x y ∈ R → pair x z ∈ R → y = z) →
    (∀ x y, pair x y ∈ R → ∃ z, pair y z ∈ R) →
    ∀ x y, pair x y ∈ R →
      ∃ u : ℕ → ZFSet.{0}, graph u ∈ E ∧ u 0 = x ∧ ∀ n, pair (u n) (u (n+1)) ∈ R

/-- Compile a table into a finite nesting of binary choices. -/
private theorem finiteChoice {U V : Type} (P : (U → V) → Prop)
    {n : ℕ} (s : Fin n → U → Bool) (f : (Fin n → Bool) → U → V)
    (hf : ∀ p, P (f p))
    (h : ∀ i g k, P g → P k → P (fun x => if s i x then g x else k x)) :
    P (fun x => f (fun i => s i x) x) := by
  induction n with
  | zero =>
    have h0 (x : U) : (fun i => s i x) = (fun _ => false) :=
      funext fun i => Fin.elim0 i
    simp only [h0]
    exact hf _
  | succ n ih =>
    let t (i : Fin n) := s i.succ
    let a (d : Bool) (q : Fin n → Bool) := f (Fin.cons d q)
    have ha (d) := ih t (a d) (fun q => hf _) (fun i => h i.succ)
    have eq : (fun x => f (fun i => s i x) x) =
        (fun x => if s 0 x then a true (fun i => t i x) x else a false (fun i => t i x) x) := by
      funext x
      have hh := Fin.cons_self_tail (fun i => s i x)
      change Fin.cons (s 0 x) (fun i : Fin n => s i.succ x) = (fun i => s i x) at hh
      cases h0 : s 0 x <;> rw [h0] at hh <;> simp [a,t,hh]
    rw [eq]
    exact h 0 _ _ (ha true) (ha false)

namespace FiniteFragment
variable {E : ZFSet.{0}} (L : FiniteFragment E)
include L

theorem finiteCases {n : ℕ} (f : (Fin n → Bool) → Cantor → Cantor)
    (hf : ∀ p, Internal E (f p)) :
    Internal E (fun x => f (fun i => x i.val) x) :=
  finiteChoice (Internal E) (fun i x => x i.val) f hf
    (fun i _ _ h₁ h₂ => L.test i.val h₁ h₂)

theorem boolean {n : ℕ} (v : (Fin n → Bool) → Bool)
    (F : Fin n → (Points E → Bool) → Points E → Bool)
    (hf : ∀ i, Operator E (F i)) :
    Operator E (fun A p => v (fun i => F i A p)) :=
  finiteChoice (U := (Points E → Bool) × Points E) (V := Bool)
    (fun f => Operator E (fun A p => f (A,p)))
    (fun i z => F i z.1 z.2) (fun b _ => v b) (fun b => L.constant (v b))
    (fun i g k hg hk => L.choose (hf i) (G := fun A p => g (A,p)) (H := fun A p => k (A,p)) hg hk)

/-- A raw functional graph of pairs determines its trajectory by ordinary
recursion. Verify functionality and closure of the graph of our operator,
then identify every iterate by induction. -/
theorem iterate (G : Family E → Family E) (hg : opGraph G ∈ E) (A : Family E) :
    graph (fun n => subset ((G^[n]) A).val) ∈ E := by
  have inj : Function.Injective (fun B : Family E => subset B.val) := by
    intro B C he
    apply Subtype.ext
    funext p
    apply Bool.eq_iff_iff.mpr
    change subset B.val = subset C.val at he
    rw [← mem_subset, he, mem_subset]
  have edge (B : Family E) : pair (subset B.val) (subset (G B).val) ∈ opGraph G :=
    ZFSet.mem_range.2 ⟨B,rfl⟩
  have single (x y z) (hy : pair x y ∈ opGraph G) (hz : pair x z ∈ opGraph G) : y = z := by
    obtain ⟨B,hB⟩ := ZFSet.mem_range.mp hy
    obtain ⟨C,hC⟩ := ZFSet.mem_range.mp hz
    obtain ⟨hx,ey⟩ := ZFSet.pair_injective hB
    obtain ⟨hx',ez⟩ := ZFSet.pair_injective hC
    obtain rfl := inj (hx.trans hx'.symm)
    exact ey.symm.trans ez
  have closed (x y) (h : pair x y ∈ opGraph G) : ∃ z, pair y z ∈ opGraph G := by
    obtain ⟨B,hB⟩ := ZFSet.mem_range.mp h
    rw [← (ZFSet.pair_injective hB).2]
    exact ⟨_,edge (G B)⟩
  obtain ⟨u,hu,hzero,hstep⟩ := L.recursion _ hg single closed _ _ (edge A)
  have eq : u = fun n => subset ((G^[n]) A).val := by
    funext n
    induction n with
    | zero => exact hzero
    | succ n ih =>
      have h := hstep n
      rw [ih] at h
      rw [Function.iterate_succ_apply']
      exact single _ _ _ h (edge _)
  exact eq ▸ hu

theorem strip : Internal E stripPhysicalTag := L.drop 1 2 false

theorem cons (b : Bool) : Internal E (prependRecordBit b) := by
  convert L.prepend b using 1
  funext x i
  cases i <;> rfl

theorem taggedRecord (d : Bool) (u : ℕ) : Internal E (taggedPhysicalRecord d u) := by
  have hu : Internal E (unaryTaggedTail u) := by
    induction u with
    | zero => exact L.cons false
    | succ u ih => exact L.comp (L.cons true) ih
  exact L.comp (L.cons d) hu

/-- Only the entries specified by a finite table need restricted graphs. -/
theorem child {n : ℕ} (T : Table n) (θ : ℕ → Cantor → Cantor)
    (hθ : ∀ p t, Internal E (θ (T p t).1)) (t : Fin 64) :
    Internal E (fun x => borelChild (fun _ => Set.univ) (fun j x => θ j x.val) T x t) := by
  let f (p : Fin n → Bool) :=
    taggedPhysicalRecord (T p t).2.1 (T p t).2.2 ∘ θ (T p t).1 ∘ stripPhysicalTag
  have hf (p) : Internal E (f p) :=
    L.comp (L.taggedRecord _ _) (L.comp (hθ p t) L.strip)
  have he : (fun x => borelChild (fun _ => Set.univ) (fun j x => θ j x.val) T x t) =
      (fun x => if ∃ k, x (k+1) = false then f (fun i => x i.val) x else fun _ => false) := by
    funext x
    simp only [borelChild, borelStep, Set.mem_univ, dite_true, f, Function.comp_apply]
  rw [he]
  exact L.branch 1 false (L.finiteCases f hf) L.zeros

/-- From the graph of a transition one obtains the real of membership
answers along its iterates by recursion and separation. -/
theorem itinerary {G : Family E → Family E} (hg : opGraph G ∈ E)
    (A : Family E) (p : Points E) :
    real (fun n => ((G^[n]) A).val p) ∈ E := by
  have h := L.traces.sectionAt _ (L.iterate G hg A) (encode p)
    (L.base.pair p.1.property p.2.property)
  simpa [mem_subset] using h

/-- Build the actual 64 inverse images, take the Boolean vote and iterate.
At each depth the resulting subset agrees pointwise with the public query. -/
theorem total {n : ℕ} (T : Table n) (θ : ℕ → Cantor → Cantor)
    (hθ : ∀ p t, Internal E (θ (T p t).1))
    {x y : Cantor} (hx : real x ∈ E) (hy : real y ∈ E) :
    real (totalDecode θ T (x,y)) ∈ E := by
  let S : Family E := ⟨_, L.cylinder 0 0 Bool.xor⟩
  let step (i : Fin 64) := lift (L.child T θ hθ i)
  let F (i : Fin 64) (A : Points E → Bool) := A ∘ step i
  obtain ⟨G,hg,he⟩ := L.boolean borelVote F (fun i => L.inverseImage (L.child T θ hθ i))
  have correct (m : ℕ) (p : Points E) :
      ((G^[m]) S).val p = totalDecode θ T (p.1.val,p.2.val) m := by
    induction m generalizing p with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', he]
      exact congrArg borelVote (funext fun i => ih (step i p))
  let p : Points E := (⟨x,hx⟩, ⟨y,hy⟩)
  have eq : (fun n => ((G^[n]) S).val p) = totalDecode θ T (x,y) :=
    funext fun m => correct m p
  rw [← eq]
  exact L.itinerary hg S p

end FiniteFragment
end IU1082
