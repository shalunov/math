import IU1712RawPort
/-! Choose the actual names of each refinement range, each injection and each obstruction before generic evaluation. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2800000
noncomputable section
universe u
namespace IU1712.Stock
open IUActualGroundForcing MixedBV.Ground MixedBV.Ground.Relative ZFSet
open IU1712.Code IU1712.Join
open Cardinal Order EastonGround EastonBV SparseSpectrum MixedBV
open scoped Classical
variable {P : Type u} [Preorder P] {S : Stage P} {G : Set S.forcing.Conditions}
  {J I : Type u} {K L X Y : ZFSet.{u}} {r v : Cardinal.{u}} {l : Levels r} {m : Arrow}
local notation "Alg" => PosetRO P
local notation "Vtx" => DeltaCount.Stage r
local notation "Matrix" => BooleanSimpleGraph Alg Vtx
local notation "Base" => ord r.ord
local notation "lab" => atOrd r.ord
local notation "Ext" => extension S.forcing G
local notation "Raw" => Relative.Code S.forcing
local notation "pc" => S.code.carrier
local notation "pt" => S.code.tag
variable (b : GroundZF S.M) (ac : OrdinalChoice S.M) (g : Generic S.forcing G)

variable {s : Slots J K}
  {A : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage r)}
  {H : J → BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage r)}

def NamedSquare (S : Stage P) (f : Vtx → Vtx → Alg) : Prop :=
  ∃ n : Relative.Code S.forcing, ∀ {G : Set S.forcing.Conditions} (g : Generic S.forcing G),
      n.get G = traceSet g r f

def NamedRange (S : Stage P) (q : P → P) : Prop :=
  S.groundSet (Set.range q) ∈ S.M ∧ ∃ n : Relative.Code S.forcing,
    ∀ {G : Set S.forcing.Conditions}, Generic S.forcing G →
      n.get G = S.groundSet (Set.range q) ∧ ∃ p, S.iso (q p) ∈ G

include b in
theorem rangeRaw {q : P → P} (u : Selected S q) :
    NamedRange S (fun p => q (u.source p)) := by
  obtain ⟨_,n,t⟩ := selectionNames b u
  exact ⟨u.range_mem,n,fun {G} g => (t g).2⟩

def NamedPorts (S : Stage P) (A : Matrix) : Prop :=
  ∀ x, ∃ w : ∀ p, Port A x p, NamedRange S (fun p => (w p).q) ∧
    ∀ p, ∃ n : Relative.Code S.forcing, ∀ {G : Set S.forcing.Conditions} (g : Generic S.forcing G),
      n.get G = portCode g (w p) ∧ ∀ y, Split S (fun i => (w p).row i y)

include b ac in
theorem namesPorts (hl : Base ∈ S.M) (h : RawPorts S A) : NamedPorts S A := by
  intro x
  obtain ⟨w,k,t⟩ := h x
  obtain ⟨u⟩ := chooseRefinements b ac (fun p => (w p).sub) (graphCode b k)
  let v := fun p => rebasePort (w (u.source p)) (u.refines p)
  refine ⟨v,rangeRaw b u,?_⟩
  intro p
  have r' : portBits S (v p) := t (u.source p)
  obtain ⟨n,a⟩ := portRaw b hl _ r'
  have hk := portLimit (S := S) hl (v p)
  exact ⟨n,fun {G} g => ⟨a g,fun y => incSplit b hk (col b hk hl r' y)⟩⟩

def NamedPlan (S : Stage P) (s : Slots J K) (w : Plan P l m J) : Prop :=
  (∃ n : Relative.Code S.forcing, ∀ {G : Set S.forcing.Conditions} (g : Generic S.forcing G),
    n.get G = packHosts s (fun i => traceSet g r (w.hosts i).bit)) ∧
  (∀ i, NamedPorts S (w.hosts i)) ∧
  ∀ A a, Square S r A.bit →
    NamedRange S (fun p => (w.move A a p).q) ∧
    ∀ p, let z := w.move A a p
         NamedSquare S z.f ∧
         (∀ hv x y, NamedSquare S (reverseRow z.valid hv x y)) ∧
         ∀ {G : Set S.forcing.Conditions} (g : Generic S.forcing G), Readable g z.valid

theorem namesUp (hk : K ∈ S.M) (hl : Base ∈ S.M) {w : Plan P l m J}
    (h : UpTable S s w) : NamedPlan S s (editedPlan (S := S) b ac w) := by
  refine ⟨hostRaw b hk hl h.1,fun i => namesPorts b ac hl (h.2.1 i),?_⟩
  intro A a d
  obtain ⟨k,t⟩ := h.2.2 A a d
  obtain ⟨u,e⟩ := pickedMove b ac (w.move A a) k
  let R (v : ∀ p, Move l m A w.hosts p) := NamedRange S (fun p => (v p).q) ∧
    ∀ p, let z := v p
         NamedSquare S z.f ∧
         (∀ hv x y, NamedSquare S (reverseRow z.valid hv x y)) ∧
         ∀ {G : Set S.forcing.Conditions} (g : Generic S.forcing G), Readable g z.valid
  change R (selectMove (S := S) b ac (w.move A a))
  rw [e]
  refine ⟨rangeRaw b u,?_⟩
  intro p
  have j := t (u.source p)
  have aux (z : Move l m A w.hosts (u.source p)) (j : Coefficients S z.valid) :
      NamedSquare S z.f ∧
        (∀ hv x y, NamedSquare S (reverseRow z.valid hv x y)) ∧
        ∀ {G : Set S.forcing.Conditions} (g : Generic S.forcing G), Readable g z.valid :=
    ⟨traceRaw b hl j.1,fun hv x y => traceRaw b hl (j.2 hv x y),
      fun {G} g => readable b g hl d (component b hk hl h.1 z.slot) j⟩
  exact aux (w.move A a (u.source p)) j

def NamedDown (S : Stage P) (s : Slots J K) (w : Book P l .valency v J)
    (low : ¬ price v .valency ≤ #J) : Prop :=
  ∀ H a, Bundle S s H → NamedRange S (fun p => (w.down low H a p).q) ∧
    ∀ p, let Y := (w.down low H a p).guest
         NamedSquare S Y.bit ∧ NamedPorts S Y ∧ ∀ i, Supported S l .valency Y (H i)

theorem namesDown (hk : K ∈ S.M) (hl : Base ∈ S.M) {w : Book P l .valency v J}
    {low : ¬ price v .valency ≤ #J} (h : DownTable S s w low) :
    NamedDown S s (editedBook (S := S) b ac w) low := by
  intro H a d
  obtain ⟨k,t⟩ := h H a d
  obtain ⟨u,e⟩ := pickedBad b ac (w.down low H a) k
  simp only [editedBook,e]
  refine ⟨rangeRaw b u,?_⟩
  intro p
  obtain ⟨dx,i⟩ := t (u.source p)
  exact ⟨traceRaw b hl dx,namesPorts b ac hl i,fun j => support b hl l dx (component b hk hl d j)⟩

end IU1712.Stock
end
