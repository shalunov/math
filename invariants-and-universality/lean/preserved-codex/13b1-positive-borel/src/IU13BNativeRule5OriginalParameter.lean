import IU13BNativeRule5ActualRows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 30000000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}}

/-- One compressed parameter t works before any α or E is chosen.
The internal padding is read directly from the actual lower assignment. -/
theorem actual_prefix {δ H θ Tower β q h a : V.obj}
    (d : Inaccessible V δ) (lev : levels V δ H)
    (o : V.Ordinal θ) (w : levels V θ Tower) (bt : V.mem (V.succ β) (V.succ θ))
    (db : V.mem δ β) (qw : V.mem q V.omega)
    (hm : V.Map h V.omega (V.app Tower (V.succ β)))
    (cut : NativePaddedDcpPrefix V (V.app Tower β) V.omega V.empty q h a) :
    let U := V.app Tower (V.succ β)
    let Low := V.app Tower β
    let Stamp := V.app H V.omega
    ∃ t, V.mem t U ∧ V.mem t Low ∧ Valid V U Low Stamp V.omega V.empty V.one t ∧
      Packs V Low Stamp t a ∧
      (∀ j, V.mem j q → Retained V U Stamp V.empty V.one t j (V.app h j)) ∧
      (∀ j, V.mem j V.omega → ¬ V.mem j q → ReadValue V Low Stamp V.empty V.one t j V.empty) := by
  intro U Low Stamp
  have od := d.1.1
  have bθ := below_le o bt (at_top _ _)
  have bo := ord_mem o bθ
  obtain ⟨Wb,wb⟩ := w.restrict o bθ
  have eqb : Low = V.app Wb β := w.agree wb o (below_top bθ) (at_top _ _)
  have inc : V.sub (V.app H δ) Low := by
    rw [← w.agree lev o (below_top (o.1 _ bθ _ db)) (at_top _ _)]
    exact w.mono o (below_top bθ) db
  obtain ⟨Wω,wω⟩ := lev.restrict od d.2.1
  have tg : Tags V Stamp := by
    unfold Stamp
    rw [lev.agree wω od (below_top d.2.1) (at_top _ _)]
    exact ⟨wω.ordinals V.omega_ord (at_top _ _),
      fun _ _ x y => rank_limit_closed_ordered wω V.omega_ord V.laws.infinity.1.2 x y⟩
  have sp : V.mem (V.power Stamp) Low := level_power d lev inc d.2.1
  have build : ∃ t, V.mem t Low ∧ Valid V U Low Stamp V.omega V.empty V.one t ∧
      Packs V Low Stamp t a := by
    change NativePaddedDcpPrefix V Low V.omega V.empty q h a at cut
    rw [eqb] at cut sp ⊢
    exact pack_valid_prefix bo wb tg sp qw cut
  obtain ⟨t,tl,v,pk⟩ := build
  refine ⟨t,w.mono o bt (at_top _ _) _ tl,tl,v,pk,?_,?_⟩
  · intro j jq
    have jw := V.omega_ord.1 _ qw _ jq
    obtain ⟨x,r,s⟩ := cut.2.1 j jq
    rw [map_at hm r,← map_at pk.1 s]
    exact ⟨(native_inside_value_iff o w bt).mpr (pk.1.2 _ jw).1,
      fun z _ zi => pk.2 j jw z ((native_inside_value_iff o w bt).mp zi)⟩
  · intro j jw out
    exact map_at pk.1 (cut.2.2 j jw out) ▸ pk.2 j jw

theorem same_actual_stack {Low U Stamp t Small e a : V.obj}
    (tr : V.isTrans Low) (p : Packs V Low Stamp t a) (r : Packs V Low Small e a) :
    SamePackedStack V U Low V.omega V.empty V.one Stamp t Small e :=
  fun _ jw _ xl => (packed_entry tr p jw xl).trans (packed_entry tr r jw xl).symm

end IU13B1.RankClock.Rule5.Scope
