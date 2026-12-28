import IU1712Tables
/-! Computing the least active port and its graph inside the actual extension. -/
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

variable {A : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage r)}
  {x : DeltaCount.Stage r} {p : P}

def portBits (S : Stage P) (w : Port A x p) : Prop :=
  Bits S (ordSlots w.k.ord) (ordSlots r.ord) w.row

theorem portLimit (hl : Base ∈ S.M) (w : Port A x p) : ord w.k.ord ∈ S.M :=
  S.down hl (ZFSet.mk_mem_iff.mpr (ordPreset_mem_of_lt (ord_lt_ord.mpr w.small)))

include b in
theorem portInside (hl : Base ∈ S.M) (w : Port A x p) (h : portBits S w) :
    portCode g w ∈ Ext := by
  have hk := portLimit (S := S) hl w
  obtain ⟨D,hd,_,d⟩ := readBits b g hk hl h
  have U := generic_space b g
  have inc := ground_subset_extension S.forcing (b.basic.checkFragment S.forcing) g
  have v : Params Ext (fun _ => D) := fun _ => hd
  obtain ⟨F,hf,s,k⟩ := cutPairs U (inc hl) (inc hk) v
    (d := fun y i => pair i y ∈ D ∧ ∀ j ∈ i, pair j y ∉ D)
    ((Test.edge U Slot.new Slot.new.up (parameter v 0).up.up).and
      (Test.every U Slot.new (Test.edge U Slot.new Slot.new.up.up (parameter v 0).up.up.up).not))
  have least (y : live g w) (j : w.k.ord.ToType) (a : (S.generic g).point.sees (w.row j y.val)) :
      ¬ j < first g w y := wellFounded_lt.not_lt_min
        {i | (S.generic g).point.sees (w.row i y.val)} a
  have eq : portCode g w = F := by
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      obtain ⟨y,rfl⟩ := ZFSet.mem_range.mp hz
      refine (k _ _).mpr ⟨listed _ y.val,listed _ (first g w y),
        (d _ _).mpr (first_hit g w y),?_⟩
      intro t ht e
      have sub : t ∈ ord w.k.ord := by
        obtain ⟨j,hj⟩ := (Stage.ordinal_elements (first g w y).toOrd.val _).mp ht
        rw [hj]
        exact ZFSet.mk_mem_iff.mpr (ordPreset_mem_of_lt
          (j.toOrd.property.trans (first g w y).toOrd.property))
      obtain ⟨j,rfl⟩ := (ordSlots _).onto _ sub
      exact least y j ((d _ _).mp e) ((listed_lt _).mp ht)
    · intro hz
      obtain ⟨y,hy,i,hi,rfl⟩ := mem_prod.mp (s hz)
      obtain ⟨j,rfl⟩ := (ordSlots _).onto _ hi
      obtain ⟨t,rfl⟩ := (ordSlots _).onto _ hy
      obtain ⟨_,_,a,n⟩ := (k _ _).mp hz
      have live' := (d j t).mp a
      let y : live g w := ⟨t,j,live'⟩
      have e : first g w y = j := le_antisymm (not_lt.mp (least y j live'))
        (not_lt.mp (fun lt => n _ ((listed_lt _).mpr lt) ((d _ _).mpr (first_hit g w y))))
      apply ZFSet.mem_range.mpr
      exact ⟨y,congrArg (pair (lab t)) (congrArg (atOrd _) e)⟩
  rwa [eq]

def RawPorts (S : Stage P) (A : Matrix) : Prop :=
  ∀ x, ∃ w : ∀ p, Port A x p, Presented S (fun p => (w p).q) ∧ ∀ p, portBits S (w p)

def rebasePort (w : Port A x p) {q : P} (e : w.q ≤ q) : Port A x q :=
  ⟨_,e,w.k,w.small,w.row,w.one,w.all⟩

include b ac in
theorem portCodes (hl : Base ∈ S.M) (h : RawPorts S A) : PortCodes g A := by
  intro x
  obtain ⟨w,c,d⟩ := h x
  obtain ⟨u⟩ := chooseRefinements b ac (fun p => (w p).sub) (graphCode b c)
  let v := fun p => rebasePort (w (u.source p)) (u.refines p)
  refine ⟨v,u.range_mem,?_⟩
  intro p _
  have k : portBits S (v p) := d (u.source p)
  have hk := portLimit (S := S) hl (v p)
  exact ⟨portInside b g hl _ k,fun y => incSplit b hk (col b hk hl k y)⟩

end IU1712.Stock
end
