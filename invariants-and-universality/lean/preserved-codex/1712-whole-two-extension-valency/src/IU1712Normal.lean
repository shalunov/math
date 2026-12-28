import IU1712ForestTest
/-! Every original legal guest has a ground incidence table and an accepted Boolean presentation, also for forests. -/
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
  {D E : ZFSet.{u}}

include b in
theorem acyclicOn (hl : Base ∈ S.M) (hd : D ∈ S.M)
    (d : ∀ x y p, Cell S.M D (lab x) (lab y) (pt p) ↔ condition p ≤ A.bit x y)
    {p : P} (safe : ∀ q ≤ p, Safe S.M Base D (pt q)) :
    Wood.Acyclic A (condition p) := by
  have B := groundFrame b
  have U := ground_space S.forcing b
  intro T ne
  apply Stage.dense_le
  intro q hq
  obtain ⟨w,hw,dec⟩ := decideFinite (Finset.univ : Finset (T × T))
    (fun i => A.bit i.1.val i.2.val) q
  have args := two hd (S.down S.carrier_mem (S.code.tag_mem w))
  obtain ⟨Z,hz,_,z⟩ := cutPairs U hl hl args (d := fun x y => Cell S.M D x y (pt w))
    (cellTest U (parameter args 0).up.up Slot.new.up Slot.new (parameter args 1).up.up)
  have leaves := (leafTest B).mpr (safe w (hw.trans hq) Z hz
    (fun x hx y hy => (z _ _).trans ((and_iff_right hx).trans (and_iff_right hy))))
  let f (x : T) := lab x.val
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (listed_inj _ e)
  have ins (i : T) := S.down hl (listed _ i.val)
  obtain ⟨x,hx⟩ := ne
  have sub : ∀ i ∈ ZFSet.range f, i ∈ Base := by
    intro i hi
    obtain ⟨j,rfl⟩ := ZFSet.mem_range.mp hi
    exact listed _ j.val
  obtain ⟨i,hi,k⟩ := leaves _ (finite_range_mem B f ins) sub (finite_into B f inj ins)
    ⟨_,ZFSet.mem_range_self ⟨x,hx⟩,rfl⟩
  obtain ⟨a,rfl⟩ := ZFSet.mem_range.mp hi
  refine ⟨w,hw,le_iSup_of_le a (le_iInf fun y => le_iInf fun v => le_iInf fun n => ?_)⟩
  have e (y : T) : pair (f a) (f y) ∈ Z ↔ condition w ≤ A.bit a.val y.val :=
    (z _ _).trans ((and_iff_right (listed _ a.val)).trans
      ((and_iff_right (listed _ y.val)).trans (d _ _ _)))
  rcases dec (a,y) (Finset.mem_univ _) with ey|ey
  · rcases dec (a,v) (Finset.mem_univ _) with ev|ev
    · exact (n (inj (k _ (ZFSet.mem_range_self y) _ (ZFSet.mem_range_self v)
        ((e y).mpr ey) ((e v).mpr ev)))).elim
    · exact ev.trans (compl_le_compl inf_le_right)
  · exact ey.trans (compl_le_compl inf_le_left)

def restrictGraph (p : P) (A : Matrix) : Matrix where
  bit x y := condition p ⊓ A.bit x y
  symm x y := by rw [A.symm x y]
  loopless x := by rw [A.loopless x,inf_bot_eq]

include b in
theorem forestVersion (ho : omega ∈ Ext) (hl : Base ∈ S.M) (h : Leaves Ext omega Base E)
    (t : Trace g r A.bit E) (a : Capped l A) (d : Square S r A.bit) :
    ∃ H : Matrix, Accepted l .forest H ∧ Square S r H.bit ∧ Trace g r H.bit E := by
  obtain ⟨D,hd,j⟩ := cells b hl hl d
  obtain ⟨p,hp,safe⟩ := forestPoint b g ho hl h t hd j
  have acy := acyclicOn b hl hd (A := A) j safe
  have capped : Capped l (restrictGraph p A) := by
    apply (capped_iff _ _).mpr
    exact fun x => shrink (fun _ => inf_le_right) ((capped_iff _ _).mp a x)
  have U := ground_space S.forcing b
  refine ⟨_,⟨capped,Wood.acyclic_mask acy (fun _ _ => le_rfl)⟩,
    incMeet b (U.prod hl hl) (cone b (U.prod hl hl) _ p) d,?_⟩
  intro x y
  exact (t x y).trans ⟨fun e => (S.generic g).point.meet ⟨p,hp,le_rfl⟩ e,
    fun e => (S.generic g).point.up inf_le_right e⟩

include b ac in
theorem normalGuests (hr : 0 < r) (ho : omega ∈ Ext) (hl : Base ∈ S.M)
    (l : Levels r) (m : Arrow) : Normal g l m := by
  intro D hd h
  have fr := finiteFrame b.basic g ho
  have B := groundFrame b
  have hk := B.add B.empty B.empty
  let s : Slots (ULift.{u} Unit) (insert ∅ (∅ : ZFSet.{u})) :=
    ⟨fun _ => ∅,fun _ _ _ => Subsingleton.elim _ _,fun _ => mem_insert _ _,
      fun i hi => ⟨⟨()⟩,((mem_insert_iff.mp hi).resolve_right (notMem_empty _)).symm⟩⟩
  let Y := fun _ : ULift.{u} Unit => D
  have hf : packHosts s Y ∈ Ext :=
    finite_range_mem fr _ (fun _ => fr.pairs fr.empty hd)
  have fam := packed (m := .valency) (O := omega) (X := Base) s Y
    (fun _ => ⟨hd,h.1,h.2.1,rfl⟩)
  obtain ⟨H,a,u,t⟩ := normalRosters b ac g hr hk hl l s _ hf fam
  let i : ULift.{u} Unit := ⟨()⟩
  have d := component b hk hl u i
  have k : Trace g r (H i).bit D := t i D (ZFSet.mem_range_self (f := fun j => pair (s.key j) (Y j)) i)
  cases m with
  | ordinary | valency => exact ⟨_,a i,d,k⟩
  | forest => exact forestVersion b g ho hl h.2.2 k (a i) d

end IU1712.Stock
end
