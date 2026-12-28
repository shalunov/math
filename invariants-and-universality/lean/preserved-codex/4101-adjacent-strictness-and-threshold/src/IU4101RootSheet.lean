import IU4101SheetRelation
import IU4101GroundTruth
import IU4101SyncCommonSchedule
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace IU4101Sync
open IU16410 IU823FO IU4101Fusion IU4101ActualRelative IU222FO.ActualRelative
open IU4101Chart IU4101CodedForce IU4101CodedForce.Ground IU4101InternalCollapse
open IU4101InternalDiagonal IU4103
attribute [local instance] IU4101Fusion.instMem
universe u
variable {M : Model.{u}} {p : Real M} {b c T A₀ L O : M.obj}
variable {s : Setting M} (π : PresentationIn s p b c T A₀ L O)
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000

def deck (W H U d Slots : (inner p).obj) : Deck (inner p) :=
  ⟨π.H.a,π.c₀,π.b₀,π.H.L,W,H,U,d,Slots,π.X,π.B,π.edges,π.labels,π.outputs⟩

structure Sheet (W H U d Slots S : (inner p).obj) where
  B : (inner p).obj
  T : (inner p).obj
  P : (inner p).obj
  G : (inner p).obj
  R : (inner p).obj
  At : (inner p).obj
  J : (inner p).obj
  Z : (inner p).obj
  X : (inner p).obj
  cut : CutBank π.c₀ π.b₀ H S B
  sys : System (inner p).omega π.b₀ π.H.L B Slots U d T P G
  read : Readout (inner p).omega π.H.a π.b₀ π.H.L W B Slots P G
    π.X π.B π.edges π.labels R At J Z
  side : Side (inner p).omega π.H.a π.H.L (addresses (inner p)) (inner p).omega H
    P G (observations P π.outputs Z) X

variable {π} {W H U d Slots S A : (inner p).obj}

theorem sheet_tree (sp : Supply (inner p).omega π.H.a π.H.L π.c₀ π.b₀ H A U d Slots) :
    Tree (inner p).omega π.H.a π.H.L (addresses (inner p)) (inner p).omega H :=
  ⟨π.H.ord,π.H.ladder,fun i ia il n => (inner_slots s π.H i ia il n).symm,
    (addresses_spec (inner p)).1,sp.banks,sp.steps⟩

theorem sheet_exists (W : (inner p).obj)
    (sp : Supply (inner p).omega π.H.a π.H.L π.c₀ π.b₀ H A U d Slots)
    (sc : IU4102.succ π.c₀ π.b₀) (space : IU4102.Native.SpacedLadders (inner p).omega π.H.a π.H.L)
    (live : Live A S) : Nonempty (Sheet π W H U d Slots S) := by
  obtain ⟨B,T',P,G,cut,rich,cc,fr,_,fl,re⟩ :=
    sp.all_subsets (inner_zf p) (inner_choice p) (innerOmega p) π.H.ord space sc live
  obtain ⟨R,At,J,Z,rd⟩ := readout_exists (inner_zf p) π.me π.wf π.H.a π.b₀ π.H.L W B Slots
    P G π.X π.B π.labels
  obtain ⟨X,side⟩ := chart_side s π (sheet_tree sp) fr rd.2.2.2
  exact ⟨⟨B,T',P,G,R,At,J,Z,X,cut,⟨rich,sp.schedule,cc,fl,re⟩,rd,side⟩⟩

theorem Sheet.records (t : Sheet π W H U d Slots S) {C y q : (inner p).obj}
    (v : IU4102.val t.X π.c₀ C) (settled : IU4102.rel C (origin (inner p)).v y q) :
    Records (deck π W H U d Slots) S y :=
  ⟨t.B,t.T,t.P,t.G,t.R,t.At,t.J,t.Z,t.X,C,q,t.cut,t.sys.collapse,t.read,t.side.names,v,settled⟩
theorem sheet_of_record
    (sp : Supply (inner p).omega π.H.a π.H.L π.c₀ π.b₀ H A U d Slots)
    (sc : IU4102.succ π.c₀ π.b₀) (space : IU4102.Native.SpacedLadders (inner p).omega π.H.a π.H.L)
    (live : Live A S) {y : (inner p).obj} (r : Records (deck π W H U d Slots) S y) :
    ∃ (t : Sheet π W H U d Slots S), ∃ C q, q ∈ t.P ∧ IU4102.val t.X π.c₀ C ∧
      IU4102.rel C (origin (inner p)).v y q := by
  obtain ⟨B,T',P,G,R,At,J,Z,X,C,q,cut,cc,rd,names,v,h⟩ := r
  obtain ⟨t⟩ := sheet_exists W sp sc space live
  obtain ⟨B₀,one⟩ := cut_bank_exists (inner_zf p) π.H.ord (typed sp.banks sp.top).1 sc sp.banks S
  have eq : t.B = B := ((one _).mp t.cut).trans ((one _).mp cut).symm
  have sys := same_collapse (inner_zf p)
    (show System (inner p).omega π.b₀ π.H.L B Slots U d t.T t.P t.G from eq ▸ t.sys) cc
  have tr := sheet_tree sp
  have sd : Side (inner p).omega π.H.a π.H.L (addresses (inner p)) (inner p).omega H
      P G (observations P π.outputs Z) X :=
    ⟨cc.frame,observations_down (inner_zf p) π.outputs cc.frame rd.2.2.2,names,
      names_sound (inner_zf p) tr.height tr.ladder tr.slots cc.frame tr.branch names⟩
  exact ⟨⟨B,T',P,G,R,At,J,Z,X,cut,sys,rd,sd⟩,C,q,((names.2 _ _ v _ _ _).mp h).2.2.1,v,h⟩

end IU4101Sync
