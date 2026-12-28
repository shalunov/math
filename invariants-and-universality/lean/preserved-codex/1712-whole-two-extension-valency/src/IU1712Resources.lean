import IU1712Responses
/-! Construct the precise high- and low-budget Resources and the complete ordinary, forest and valency receivers. -/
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


def Enough (l : Levels r) (m : Arrow) (v : Cardinal.{u}) (s : Slots J K) : Prop :=
  Resources g l m v s ∧
    ∃ w : Plan P l m J, NamedPlan S s w ∧ OutputCodes g s w ∧ Answers g l s w

def Short (l : Levels r) (v : Cardinal.{u}) (s : Slots J K)
    (low : ¬ price v .valency ≤ #J) : Prop :=
  Resources g l .valency v s ∧
    ∃ w : Book P l .valency v J, NamedDown S s w low ∧ InputCodes g s w low ∧ Defeats g l s w low

include b ac in
theorem high (hr : 0 < r) (ho : omega ∈ Ext) (hk : K ∈ S.M) (hl : Base ∈ S.M)
    (afford : price v m ≤ #J) {w : Plan P l m J} (h : UpTable S s w) : Enough g l m v s := by
  have n := namesUp b ac hk hl h
  have o := output b ac g hk hl h (normalGuests b ac g hr ho hl l m)
  let u := editedPlan (S := S) b ac w
  let z : Book P l m v J := ⟨fun _ => u,fun no => (no afford).elim⟩
  exact ⟨⟨z,fun _ => o,fun no => (no afford).elim⟩,u,n,o,respond b ac g hr ho hl n⟩

include b ac in
theorem lowBudget (hr : 0 < r) (ho : omega ∈ Ext) (hk : K ∈ S.M) (hl : Base ∈ S.M)
    {w : Book P l .valency v J} {low : ¬ price v .valency ≤ #J}
    (h : DownTable S s w low) : Short g l v s low := by
  have n := namesDown b ac hk hl h
  have o := obstruction b ac g hk hl h (normalRosters b ac g hr hk hl l s)
  let u := editedBook (S := S) b ac w
  exact ⟨⟨u,fun yes => (low yes).elim,fun _ => o⟩,u,n,o,defeat b ac g hr ho hk hl n⟩

def OneBook (S : Stage P) (l : Levels r) (m : Arrow) : Prop :=
  ∃ w : Plan P l m ((1 : Cardinal.{u}).ord).ToType, UpTable S (ordSlots (1 : Cardinal.{u}).ord) w

def LastBook (S : Stage P) (l : Levels r) : Prop :=
  ∃ w : Book P l .valency (succ r) r.ord.ToType, DownTable S (ordSlots r.ord) w (cheap r)

include b ac in
theorem oneData (hr : 1 < r) (ho : omega ∈ Ext) (hl : Base ∈ S.M)
    (e : price v m = 1) (h : OneBook S l m) :
    Enough g l m v (ordSlots (1 : Cardinal.{u}).ord) ∧ Data g l m v := by
  obtain ⟨w,u⟩ := h
  have afford : price v m ≤ #((1 : Cardinal.{u}).ord).ToType := by rw [e,mk_ord_toType]
  have k := high b ac g (zero_lt_one.trans hr) ho (oneIn (S := S) hr hl) hl afford u
  refine ⟨k,.inl ⟨e,?_⟩⟩
  obtain ⟨z,_,o,_⟩ := k.2
  exact ⟨z,fun i => ⟨entry_mem (extensionFrame b.basic g) o.1 i,o.2.1 i⟩,
    fun D => o.2.2 _ (D.mem G)⟩

include b ac in
theorem lastData (hr : 1 < r) (ho : omega ∈ Ext) (hl : Base ∈ S.M)
    (ar : Arithmetic Ext r) (h : LastBook S l) :
    Short g l (succ r) (ordSlots r.ord) (cheap r) ∧ Data g l .valency (succ r) := by
  obtain ⟨w,u⟩ := h
  have k := lowBudget b ac g (zero_lt_one.trans hr) ho hl hl u
  refine ⟨k,.inr ⟨rfl,rfl,ar,?_⟩⟩
  obtain ⟨z,_,o,_⟩ := k.2
  exact ⟨z,fun F => o.2 _ (F.mem G)⟩

def Continued (l : Levels r) : Prop :=
  (∀ m, Enough g l m 1 (ordSlots (1 : Cardinal.{u}).ord)) ∧ Three b g r 1

def Stopped (l : Levels r) : Prop :=
  Enough g l .ordinary (succ r) (ordSlots (1 : Cardinal.{u}).ord) ∧
  Enough g l .forest (succ r) (ordSlots (1 : Cardinal.{u}).ord) ∧
  Short g l (succ r) (ordSlots r.ord) (cheap r) ∧ Three b g r (succ r)

include ac in
theorem continued (side : Side P r 1) (hr : 1 < r) (ho : omega ∈ Ext) (hl : Base ∈ S.M)
    (h : ∀ m, OneBook S l m) : Continued b g l := by
  have all (m : Arrow) := oneData b ac g hr ho hl (v := 1)
    (m := m) (by cases m <;> rfl) (h m)
  exact ⟨fun m => (all m).1,three b g side hr ac ho hl (fun m => (all m).2)⟩

include ac in
theorem stopped (side : Side P r (succ r)) (hr : 1 < r) (ho : omega ∈ Ext)
    (hl : Base ∈ S.M) (ar : Arithmetic Ext r) (o : OneBook S l .ordinary)
    (f : OneBook S l .forest) (v : LastBook S l) : Stopped b g l := by
  obtain ⟨k,u⟩ := oneData b ac g hr ho hl (v := succ r) rfl o
  obtain ⟨j,t⟩ := oneData b ac g hr ho hl (v := succ r) rfl f
  obtain ⟨z,w⟩ := lastData b ac g hr ho hl ar v
  refine ⟨k,j,z,three b g side hr ac ho hl (l := l) ?_⟩
  intro m
  cases m
  · exact u
  · exact w
  · exact t

end IU1712.Stock
end
