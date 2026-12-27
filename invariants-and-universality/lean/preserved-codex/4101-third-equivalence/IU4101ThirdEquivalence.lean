import IU4101ThirdKernel

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101BottomBoard IU4101ZeroPrefix IU4101SuccessorPrefix IU4101BottomRecords IU4101FirstSuccessorAlphabet
open IU4101FirstSuccessorRecords IU4101ThirdAlphabet IU4101ThirdRecords IU4101ThirdPrefixNames IU4101ThirdPrefixReadout
open IU4101ThirdMerge IU4101ThirdSeparation IU4101ThirdKernel IU4101TwoSortPhysical IU4101TwoSortSeparation
open IU4101TwoSortSemantics IU4101ThreeSortPhysical IU4101DualSuccessorPlacement IU4101ThreeSortRoster
open IU4102.Native Classical
noncomputable section
namespace IU4101ThirdEquivalence
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 31000000
set_option maxRecDepth 9900
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

theorem symbols2_from_records {z i j D U : M.obj}
    (move : ∀ r, Record2 z i j D r → Record2 z i j U r) :
    ∀ x, Symbol2 z i j D x → Symbol2 z i j U x := by
  intro x hx
  let w := IU311Internal.unary M x
  have st := IU311Internal.tab_spec (1 : N M).v (V.const x)
  have wp : WordOn (Symbol2 z i j D) (1 : N M) w :=
    ⟨st.1,fun j h => (st.2 _ h).symm ▸ hx⟩
  have record : Record2 z i j D (M.ordered (0 : N M).v (M.ordered w M.empty)) := by
    refine ⟨0,1,0,w,M.empty,wp,⟨?_,fun j h => (M.empty_spec _ h).elim⟩,?_,rfl⟩
    · intro a
      exact ⟨fun h => (M.empty_spec _ h).elim,fun ⟨j,h,_⟩ => (M.empty_spec _ h).elim⟩
    · intro j _ h
      exact (lt0 _ h).elim
  obtain ⟨m,n,k,a,b,wa,_,_,eq⟩ := move _ record
  have e := (op_inj (op_inj eq).2).1
  subst a
  have h : n = 1 := N.ext (domain_unique wa.1 wp.1)
  subst n
  have iz := zero_in_one M
  exact (st.2 _ iz) ▸ wa.2 _ iz

theorem lower_two_preserve_reflect {P : RawPlan M} {Y p K z i j : M.obj}
    {d u : Data M} (h : Coordinates P z i j) (raw : IU311Internal.Raw M p K)
    (hy : ∀ x, M.mem x Y ↔ IU4102.graph x (IU4102.el M.omega) Bits)
    (hd : Complete P p z i j d) (hu : Complete P p z i j u)
    (r s : N M) (table : Real M) (lookup : UniformLookup table) :
    SameRoster z d.source u.source ∧ SameMaskFamily z i d.source u.source ↔
      SameRoster z (fullRender P p z i j r s table d) (fullRender P p z i j r s table u) ∧
      SameMaskFamily z i (fullRender P p z i j r s table d) (fullRender P p z i j r s table u) := by
  let a := lowerRender P p z i r table d
  let b := lowerRender P p z i r table u
  let y := fullRender P p z i j r s table d
  let v := fullRender P p z i j r s table u
  have za : read M y z = read M a z := render3_read_lower h.zero_mem h.ne₀
  have zb : read M v z = read M b z := render3_read_lower h.zero_mem h.ne₀
  have ia : read M y i = read M a i := render3_read_lower h.first_mem h.ne₁
  have ib : read M v i = read M b i := render3_read_lower h.first_mem h.ne₁
  have mid : SameRoster z y v ∧ SameMaskFamily z i y v ↔ SameRoster z a b ∧ SameMaskFamily z i a b := by
    unfold SameRoster RosterRange SameMaskFamily ActualMaskAt SelectedRange
    rw [za,zb,ia,ib]
  refine (Iff.intro ?_ ?_).trans mid.symm
  · rintro ⟨a,b⟩
    exact render_preserves_second r table hd.lower_inside hd.mid_inside hu.lower_inside hu.mid_inside raw hy
      h.zero_mem h.first_mem h.zero_void h.first_succ hd.source_raw hu.source_raw hd.base_raw hu.base_raw
      hd.lower_complete hu.lower_complete hd.mid_complete hu.mid_complete a b
  · exact render_reflects_second r (place_bottom_with_lookup table lookup)
      hd.lower_inside hd.mid_inside hu.lower_inside hu.mid_inside raw hy
      h.zero_mem h.first_mem h.zero_void h.first_succ hd.source_raw hu.source_raw hd.base_raw hu.base_raw
      hd.lower_complete hu.lower_complete hd.mid_complete hu.mid_complete

theorem rendered_three_rel_iff {P : RawPlan M} {Y p K z i j : M.obj}
    {d u : Data M} (h : Coordinates P z i j) (raw : IU311Internal.Raw M p K)
    (hy : ∀ x, M.mem x Y ↔ IU4102.graph x (IU4102.el M.omega) Bits)
    (hd : Complete P p z i j d) (hu : Complete P p z i j u)
    (r s : N M) (table : Real M) (lookup : UniformLookup table) (sectors : r ≠ s) :
    let y := fullRender P p z i j r s table d
    let v := fullRender P p z i j r s table u
    (SameRoster z d.source u.source ∧ SameMaskFamily z i d.source u.source ∧
      SameNestedMaskFamily z i j d.source u.source) ↔
      SameRoster z y v ∧ SameMaskFamily z i y v ∧ SameNestedMaskFamily z i j y v := by
  let y := fullRender P p z i j r s table d
  let v := fullRender P p z i j r s table u
  change _ ↔ SameRoster z y v ∧ SameMaskFamily z i y v ∧ SameNestedMaskFamily z i j y v
  have first := lower_two_preserve_reflect h raw hy hd hu r s table lookup
  have actual {d u : Data M} (hd : Complete P p z i j d) (hu : Complete P p z i j u)
      (b : SameRoster z d.source u.source) (m : SameMaskFamily z i d.source u.source) :=
    selected_top_iff h raw hy hd hu r s table lookup sectors b
      ((symbol_alphabet_exact hy h.zero_mem h.zero_void hd.source_raw hu.source_raw).mpr ⟨b,m⟩)
  have fromTop {d u : Data M} (hd : Complete P p z i j d) (hu : Complete P p z i j u)
      (b : SameRoster z d.source u.source) (m : SameMaskFamily z i d.source u.source)
      (rr : ∀ a, Record2 z i j d.source a → Record2 z i j u.source a) :
      let y := fullRender P p z i j r s table d
      let v := fullRender P p z i j r s table u
      ∀ V, ActualMaskAt j y V → ∃ T, ActualMaskAt j v T ∧ SelectedFirst z i y V = SelectedFirst z i v T := by
    dsimp only
    rintro V ⟨a,rfl⟩
    obtain ⟨b',eq⟩ := (hu.top_complete _).mpr (rr _ ((hd.top_complete _).mp ⟨a,rfl⟩))
    exact ⟨_,⟨b',rfl⟩,(actual hd hu b m a b').mpr eq⟩
  have toTop {d u : Data M} (hd : Complete P p z i j d) (hu : Complete P p z i j u)
      (b : SameRoster z d.source u.source) (m : SameMaskFamily z i d.source u.source)
      (nest : SameNestedMaskFamily z i j (fullRender P p z i j r s table d) (fullRender P p z i j r s table u)) :
      ∀ a, Record2 z i j d.source a → Record2 z i j u.source a := by
    intro a hr
    obtain ⟨k,rfl⟩ := (hd.top_complete a).mpr hr
    obtain ⟨_,⟨l,rfl⟩,eq⟩ := nest.1 _ ⟨k,rfl⟩
    exact (hu.top_complete _).mp ⟨l,(actual hd hu b m k l).mp eq⟩
  constructor
  · rintro ⟨b,m,top⟩
    have lower := (symbol_alphabet_exact hy h.zero_mem h.zero_void hd.source_raw hu.source_raw).mpr ⟨b,m⟩
    have same := (symbols2_agree _ _ _ _ _).mpr ⟨lower,top⟩
    have h₁ := fromTop hd hu b m (record2_mono (fun e => (same e).mp))
    have h₂ := fromTop hu hd (fun x => (b x).symm) ⟨m.2,m.1⟩ (record2_mono (fun e => (same e).mpr))
    have below := first.mp ⟨b,m⟩
    exact ⟨below.1,below.2,h₁,h₂⟩
  · rintro ⟨b,m,top⟩
    obtain ⟨b',m'⟩ := first.mpr ⟨b,m⟩
    have h₁ := symbols2_from_records (toTop hd hu b' m' top)
    have h₂ := symbols2_from_records (toTop hu hd (fun x => (b' x).symm) ⟨m'.2,m'.1⟩ ⟨top.2,top.1⟩)
    have f := (symbols2_agree _ _ _ _ _).mp (fun e => ⟨h₁ e,h₂ e⟩)
    exact ⟨b',m',f.2⟩

/-- Exact printed third-prefix meet on the original diagram. Both directions
    are proved for one fixed table and all complete actual chart outputs.
    The separate one-Borel-map certificate is not used here. -/
theorem rendered_third_prefix_iff {P : RawPlan M}
    {L C E Q W T A G K' M' B F' J Y q z i j a₃ p K : M.obj}
    (diagram : FixedDiagram M.omega P.a L C E Q W T A G K' M' P.X B F' J Y q P.O)
    (scheduled : ∀ l n r, IU4102.rel L l n r → TripleRank M.omega P.a z r)
    (tw : IU4102.tower M.omega P.a L C E Q) (lad : IU4102.ladder M.omega P.a L) (ha : IU4102.ord P.a)
    {d u : Data M} (h : Coordinates P z i j) (s₃ : IU4102.succ j a₃) (raw : IU311Internal.Raw M p K)
    (hd : Complete P p z i j d) (hu : Complete P p z i j u)
    (r s : N M) (table : Real M) (lookup : UniformLookup table) (sectors : r ≠ s) :
    IU4102.meet J a₃ d.source u.source ↔
      IU4102.meet J a₃ (fullRender P p z i j r s table d) (fullRender P p z i j r s table u) := by
  have ze := IU4103.emptyEq P.H h.zero_void M.empty_spec
  subst z
  obtain ⟨Y',ey⟩ := IU4101.rowSet tw.1 (.inl h.zero_mem)
  have hy (x : M.obj) := (ey x).trans (IU4101TargetRows.zeroRow M tw (.inl h.zero_mem) x)
  refine (exact_third_prefix diagram scheduled tw lad ha h.zero_mem h.first_mem h.second_mem h.zero_void
    h.first_succ h.second_succ s₃ hd.source_raw hu.source_raw).trans ?_
  exact (rendered_three_rel_iff h raw hy hd hu r s table lookup sectors).trans
    (exact_third_prefix diagram scheduled tw lad ha h.zero_mem h.first_mem h.second_mem h.zero_void
      h.first_succ h.second_succ s₃ (full_render_raw h raw hd r s table) (full_render_raw h raw hu r s table)).symm

end IU4101ThirdEquivalence
