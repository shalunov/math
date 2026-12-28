import IU4101RootSheet
import IU4101RichLayout
import IU4101SyncCommonIff
import IU4101ChartOriginalJoin
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4101Chart
open IU16410 IU823FO IU4101Fusion IU4101ActualRelative IU222FO.ActualRelative
open IU4101Sync IU4101CodedForce IU4101CodedForce.Ground IU4101InternalCollapse
open IU4101InternalDiagonal IU4103
attribute [local instance] IU4101Fusion.instMem
universe u
variable {M : Model.{u}} (s : Setting M)
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

/-- Exclude the original relative coded reduction itself. Every parameter in
the diagonal is internal to the same pinned presentation. -/
theorem no_jump_reduction (b c : M.obj) : ¬ JumpReduction s b c := by
  rintro ⟨T,g,A₀,L,O,p,π,α,ranks,f,sc,hz,ac,chart,_,_,_,wire,rk,_,inside⟩
  obtain ⟨lad,W,lay⟩ := IU4101Rich.wired_layout π wire
  have ca := subOfLe π.H.ord π.level _ π.below
  have cl := lay.cut ca sc
  rw [lad] at cl
  have hw := innerOmega p
  obtain ⟨e,eg,ei⟩ := count_cut hz cl.bound π.H.count
  have idx : Index π.b₀ e := ⟨eg,ei⟩
  obtain ⟨Slots,slots⟩ := cut_slots hz cl.bound π.H.count
  obtain ⟨H,A,U,d,sp⟩ := supply hz ac hw π.H.ord π.H.ladder ca slots
  have tree := sheet_tree (π := π) sp
  have exactRoot {S S' : (inner p).obj}
      (l : Sheet π W H U d Slots S) (m : Sheet π W H U d Slots S')
      {q q' : (inner p).obj} (qp : q ∈ l.P) (q'p : q' ∈ m.P) :
      Common l.X m.X π.c₀ (origin (inner p)).v (origin (inner p)).v q q' ↔ S = S' := by
    obtain ⟨_,_,sq⟩ := make_square hz l.sys m.sys
    exact actual_common_iff chart lay lad sc rk inside idx l.sys m.sys l.cut m.cut
      l.read m.read tree l.side m.side sq qp q'p
  refine no_records (deck π W H U d Slots) hz (sp.distinct π.c₀ A sp.top) ?_ ?_
  · intro S live
    obtain ⟨t⟩ := sheet_exists W sp sc cl.space live
    obtain ⟨q,qp⟩ := t.sys.collapse.start hw
    have h := (exactRoot t t qp qp).mpr rfl
    obtain ⟨C,v⟩ := total t.side.names.1 ca
    obtain ⟨y,ya,yq,_⟩ := h.read tree t.side t.side v v sp.top
    exact ⟨y,ya,t.records v yq⟩
  · intro S S' y live live' first second
    obtain ⟨l,C,q,qp,v,u⟩ := sheet_of_record sp sc cl.space live first
    obtain ⟨m,C',q',q'p,v',u'⟩ := sheet_of_record sp sc cl.space live' second
    exact (exactRoot l m qp q'p).mp ⟨C,C',y,v,v',u,u'⟩

theorem no_adjacent_code : ¬ AdjacentCode s := by
  rintro ⟨b,c,_,_,_,jump⟩
  exact no_jump_reduction s b c jump

theorem strict_quotient_ladder (ad : IU4102.AD M.omega) {L C E Q : M.obj}
    (lad : IU4102.ladder M.omega s.P.a L) (tw : IU4102.tower M.omega s.P.a L C E Q) :
    ∀ b c, IU4102.le b s.P.a → c ∈ b → ¬ IU4102.emb (IU4102.row Q b) (IU4102.row Q c) :=
  (strictness_boundary s ad lad tw).mpr (no_adjacent_code s)

#print axioms no_jump_reduction
#print axioms no_adjacent_code
#print axioms strict_quotient_ladder
end IU4101Chart
