import IU1712Selection
/-! The exact stock receivers, using formulas and incidence on particular presentations. -/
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

def MoveTable (S : Stage P) (w : Plan P l m J) (A : Matrix) (a : Accepted l m A) : Prop :=
  Presented S (fun p => (w.move A a p).q) ∧ ∀ p, Coefficients S (w.move A a p).valid

def BadTable (S : Stage P) (w : Book P l .valency v J) (low : ¬ price v .valency ≤ #J)
    (H : J → Matrix) (a : ∀ j, Accepted l .valency (H j)) : Prop :=
  Presented S (fun p => (w.down low H a p).q) ∧
    ∀ p, Square S r (w.down low H a p).guest.bit ∧ RawPorts S (w.down low H a p).guest

def UpTable (S : Stage P) (s : Slots J K) (w : Plan P l m J) : Prop :=
  Bundle S s w.hosts ∧ (∀ i, RawPorts S (w.hosts i)) ∧
    ∀ A a, Square S r A.bit → MoveTable S w A a

def DownTable (S : Stage P) (s : Slots J K) (w : Book P l .valency v J)
    (low : ¬ price v .valency ≤ #J) : Prop :=
  ∀ H a, Bundle S s H → BadTable S w low H a

def Normal (l : Levels r) (m : Arrow) : Prop :=
  ∀ D ∈ Ext, Legal m Ext omega Base Base D →
    ∃ A : Matrix, Accepted l m A ∧ Square S r A.bit ∧ Trace g r A.bit D

def NormalLists (l : Levels r) (s : Slots J K) : Prop :=
  ∀ F ∈ Ext, Code.Family .valency Ext omega Base K F →
    ∃ H : J → Matrix, (∀ j, Accepted l .valency (H j)) ∧ Bundle S s H ∧ Lists g s F H

theorem output (hk : K ∈ S.M) (hl : Base ∈ S.M) {w : Plan P l m J}
    (h : UpTable S s w) (n : Normal g l m) :
    OutputCodes g s (editedPlan (S := S) b ac w) := by
  refine ⟨pack b g hk hl h.1,fun i => portCodes b ac g hl (h.2.1 i),?_⟩
  intro D hd d
  obtain ⟨A,a,sq,t⟩ := n D hd d
  refine ⟨A,a,t,?_⟩
  obtain ⟨k,c⟩ := h.2.2 A a sq
  obtain ⟨u,e⟩ := pickedMove b ac (w.move A a) k
  simp only [editedPlan,e]
  exact ⟨u.range_mem,fun p _ => readable b g hl sq
    (component b hk hl h.1 (w.move A a (u.source p)).slot) (c (u.source p))⟩

theorem obstruction (hk : K ∈ S.M) (hl : Base ∈ S.M) {w : Book P l .valency v J}
    {low : ¬ price v .valency ≤ #J} (h : DownTable S s w low) (n : NormalLists g l s) :
    InputCodes g s (editedBook (S := S) b ac w) low := by
  refine ⟨genericCollect b g ac hl,?_⟩
  intro F hf f
  obtain ⟨H,a,sq,t⟩ := n F hf f
  refine ⟨H,a,t,?_⟩
  obtain ⟨k,c⟩ := h H a sq
  obtain ⟨u,e⟩ := pickedBad b ac (w.down low H a) k
  simp only [editedBook,e]
  refine ⟨u.range_mem,?_⟩
  intro p _
  obtain ⟨d,j⟩ := c (u.source p)
  exact ⟨traceMem b g hl d,portCodes b ac g hl j,
    fun i => support b hl l d (component b hk hl sq i)⟩

end IU1712.Stock
end
