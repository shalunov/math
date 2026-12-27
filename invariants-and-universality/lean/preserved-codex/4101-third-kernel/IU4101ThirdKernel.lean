import IU4101ThirdSeparation

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101BottomBoard IU4101ZeroPrefix IU4101SuccessorPrefix IU4101BottomRecords IU4101FirstSuccessorAlphabet
open IU4101FirstSuccessorRecords IU4101FirstSuccessorRestriction IU4101ThirdAlphabet IU4101ThirdRecords
open IU4101ThirdPrefixNames IU4101ThirdPrefixReadout IU4101TopExtensional IU4101ThirdMerge IU4101ThirdSeparation
open IU4101TwoSortPhysical IU4101TwoSortSeparation IU4101TwoSortSemantics IU4101ThreeSortPhysical
open IU4101DualSuccessorPlacement IU4101ThirdTopPlacement IU4101MiddlePlacement IU4101ThreeSortRoster
open IU4102.Native Classical
noncomputable section
namespace IU4101ThirdKernel
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 40000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

structure Data (M : Model.{u}) where
  source : M.obj
  base : M.obj
  lower : Fn M
  mid : Fn M
  top : Fn M

structure Complete (P : RawPlan M) (p z i j : M.obj) (d : Data M) : Prop where
  source_raw : M.mem d.source P.X
  base_raw : M.mem d.base P.X
  lower_inside : Inside d.lower
  mid_inside : Inside d.mid
  top_inside : Inside d.top
  lower_complete : LowerComplete p z d.source d.lower
  mid_complete : UpperComplete z i d.source d.mid
  top_complete : TopComplete z i j d.source d.top

def lowerRender (P : RawPlan M) (p z i : M.obj) (r : N M) (table : Real M) (d : Data M) :=
  render P.a z i p d.source d.base r table d.lower d.mid

def fullRender (P : RawPlan M) (p z i j : M.obj) (r s : N M) (table : Real M) (d : Data M) :=
  render3 P.a z i j p d.source d.base r s table d.lower d.mid d.top

structure Coordinates (P : RawPlan M) (z i j : M.obj) : Prop where
  zero_mem : M.mem z P.a
  first_mem : M.mem i P.a
  second_mem : M.mem j P.a
  zero_void : IU4102.void z
  first_succ : IU4102.succ z i
  second_succ : IU4102.succ i j

theorem Coordinates.ne₀ {P : RawPlan M} {z i j : M.obj} (h : Coordinates P z i j) : z ≠ j :=
  fun e => h.zero_void i (e.symm ▸ (h.second_succ i).mpr (.inr rfl))

theorem Coordinates.ne₁ {P : RawPlan M} {z i j : M.obj} (h : Coordinates P z i j) : i ≠ j :=
  fun e => IU4101.irref P.H j (e ▸ (h.second_succ i).mpr (.inr rfl))

theorem full_render_raw {P : RawPlan M} {p K z i j : M.obj}
    {d : Data M} (h : Coordinates P z i j) (raw : IU311Internal.Raw M p K)
    (hd : Complete P p z i j d) (r s : N M) (table : Real M) :
    M.mem (fullRender P p z i j r s table d) P.X :=
  (render3_actual (x:=d.source) r s table hd.lower_inside hd.mid_inside hd.top_inside raw
    h.zero_mem h.first_mem h.second_mem h.zero_void h.first_succ h.second_succ hd.base_raw).1

theorem middle_match_iff {P : RawPlan M} {Y p K z i j : M.obj}
    {d u : Data M} (h : Coordinates P z i j) (raw : IU311Internal.Raw M p K)
    (hy : ∀ x, M.mem x Y ↔ IU4102.graph x (IU4102.el M.omega) Bits)
    (hd : Complete P p z i j d) (hu : Complete P p z i j u)
    (r s : N M) (table : Real M) (lookup : UniformLookup table) (bot : SameRoster z d.source u.source)
    (a b : N M) :
    FirstValue z i (fullRender P p z i j r s table d) a = FirstValue z i (fullRender P p z i j r s table u) b ↔
      packedRecord z i d.source (d.mid a) = packedRecord z i u.source (u.mid b) :=
  first_rendered_value_iff r s table lookup hd.lower_inside hd.mid_inside hd.top_inside
    hu.lower_inside hu.mid_inside hu.top_inside raw hy h.zero_mem h.first_mem h.second_mem h.zero_void
    h.first_succ h.second_succ hd.source_raw hu.source_raw hd.base_raw hu.base_raw
    hd.lower_complete hu.lower_complete hd.mid_complete hu.mid_complete bot a b

theorem selected_top_iff {P : RawPlan M} {Y p K z i j : M.obj}
    {d u : Data M} (h : Coordinates P z i j) (raw : IU311Internal.Raw M p K)
    (hy : ∀ x, M.mem x Y ↔ IU4102.graph x (IU4102.el M.omega) Bits)
    (hd : Complete P p z i j d) (hu : Complete P p z i j u)
    (r s : N M) (table : Real M) (lookup : UniformLookup table) (sectors : r ≠ s)
    (bot : SameRoster z d.source u.source) (low : ∀ e, Symbol z i d.source e ↔ Symbol z i u.source e)
    (a b : N M) :
    let yd := fullRender P p z i j r s table d
    let yu := fullRender P p z i j r s table u
    SelectedFirst z i yd (read M (read M yd j) a.v) = SelectedFirst z i yu (read M (read M yu j) b.v) ↔
      packed2 z i j d.source (d.top a) = packed2 z i j u.source (u.top b) := by
  let yd := fullRender P p z i j r s table d
  let yu := fullRender P p z i j r s table u
  let A := read M (read M yd j) a.v
  let B := read M (read M yu j) b.v
  change SelectedFirst z i yd A = SelectedFirst z i yu B ↔ _
  have bitD (k : N M) : M.mem k.v A ↔ Edge2 z i j d.source s table (d.top a) (d.mid k) :=
    render3_upper_mem h.second_mem hd.mid_inside hd.top_inside a k
  have bitU (k : N M) : M.mem k.v B ↔ Edge2 z i j u.source s table (u.top b) (u.mid k) :=
    render3_upper_mem h.second_mem hu.mid_inside hu.top_inside b k
  have first : ∀ k l : N M, FirstValue z i yd k = FirstValue z i yu l ↔
      packedRecord z i d.source (d.mid k) = packedRecord z i u.source (u.mid l) :=
    middle_match_iff h raw hy hd hu r s table lookup bot
  have ranks (a : M.obj) : Record z i d.source a ↔ Record z i u.source a := ⟨record_mono (fun e => (low e).mp) a,record_mono (fun e => (low e).mpr) a⟩
  constructor
  · intro seteq
    apply Classical.byContradiction
    intro neq
    let W := Merge2 P z i j d.source u.source
    obtain ⟨_,wi,wj,includesD,includesU⟩ := merge2_includes P hy h.zero_mem h.first_mem h.second_mem
      h.zero_void h.second_succ hd.source_raw hu.source_raw low
    obtain ⟨l,_,lEq⟩ := packed2_complete (includesD _ ((hd.top_complete _).mp ⟨a,rfl⟩))
    obtain ⟨m,_,mEq⟩ := packed2_complete (includesU _ ((hu.top_complete _).mp ⟨b,rfl⟩))
    have diff : packed2 z i j W l ≠ packed2 z i j W m := by rwa [←lEq,←mEq]
    obtain ⟨test,valid,no,yes⟩ := distinguish_top (D:=W) raw table lookup r s sectors diff
    let label := packedRecord z i W test
    have record : Record z i W label := packed_valid_exact _ _ _ _ valid
    obtain ⟨q,dq⟩ := (hd.mid_complete label).mpr (record_mono (fun e => (wi e).mpr) _ record)
    obtain ⟨t,ut⟩ := (hu.mid_complete label).mpr (record_mono (fun e => (wj e).mpr) _ record)
    have inU : M.mem t.v B := (bitU t).mpr (by
      unfold Edge2
      rw [edge_index2_extensional s _ _ _ _ ut.symm mEq]
      exact yes)
    have sees := (selected_first_read z i yu B (FirstValue z i yu t)).mpr ⟨t,inU,rfl⟩
    obtain ⟨q',inD,du⟩ := (selected_first_read z i yd A (FirstValue z i yu t)).mp (seteq.symm ▸ sees)
    have eq := (first q' t).mp du.symm
    have bit := (bitD q').mp inD
    unfold Edge2 at bit
    rw [edge_index2_extensional s _ _ _ _ (eq.trans ut.symm) lEq,no] at bit
    exact nz bit.symm
  · intro eq
    apply M.ext
    intro a₀
    rw [selected_first_read,selected_first_read]
    constructor
    · rintro ⟨k,km,ke⟩
      obtain ⟨l,kl⟩ := (hu.mid_complete _).mpr ((ranks _).1 ((hd.mid_complete _).mp ⟨k,rfl⟩))
      refine ⟨l,(bitU l).mpr ?_,ke.trans ((first k l).mpr kl)⟩
      have o := (bitD k).mp km
      unfold Edge2 at o ⊢
      rwa [edge_index2_extensional s _ _ _ _ kl eq] at o
    · rintro ⟨l,lm,le⟩
      obtain ⟨k,kl⟩ := (hd.mid_complete _).mpr ((ranks _).2 ((hu.mid_complete _).mp ⟨l,rfl⟩))
      refine ⟨k,(bitD k).mpr ?_,le.trans ((first k l).mpr kl.symm).symm⟩
      have o := (bitU l).mp lm
      unfold Edge2 at o ⊢
      rwa [edge_index2_extensional s _ _ _ _ kl.symm eq]

end IU4101ThirdKernel
