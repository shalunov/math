import SharpActualEMCrossRows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ k v σ L Y i K O C E S W Q D F T a c P r : V.obj}
  {H : V.obj → Prop} {w : Nat → V.obj}

/-- At the original lower and upper cuts the fixed letters already
have identical truth. Compare their two realizations of the same word
and use the genuine local and adherent returns at the two ends. -/
theorem SharpEMRealizationTest.cross_fixed (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (iy : V.mem i Y)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A v W Q D F T)
    (am : V.Map a V.omega K)
    (fixed : ∀ h, V.mem h V.omega → V.app a h = A ∨ V.mem (V.app a h) (V.succ γ))
    (cc : V.mem c G.C) : V.atPair S c a ↔ V.atPair T c a := by
  obtain ⟨u,U,_,low⟩ := q.realizes _ iy
  obtain ⟨_,_,_,_,l⟩ := low.cut
  obtain ⟨j,t,X,vj,_,ht,high⟩ := q.high
  obtain ⟨_,_,_,_,h⟩ := high.cut
  have vt := h.1.1.1 _ high.height.2.1 _ vj
  have aw := sharp_em_map_widen am (sharp_actual_em_cut_sub f g (q.ord iy).2.2.1)
  have au := sharp_em_map_widen am (sharp_actual_em_cut_sub f l low.height.2.1)
  have ax := sharp_em_map_widen aw (sharp_actual_em_cut_sub g h vt)
  have cl := sharp_actual_em_adherent_return G q.facts.bound q.facts.mark q.tail
    (.inl q.hv) (.inr ht) g h vt
  have left := q.local_truth G low f l c a ((sharp_actual_em_internal_frame_codes G f.2).symm ▸ cc)
    ((sharp_actual_em_cut_stock f _).mpr am)
  have right := (sharp_actual_em_negative_closed_iff G g h vt).mp cl c a
    ((sharp_actual_em_internal_frame_codes G g.2).symm ▸ cc) ((sharp_actual_em_cut_stock g _).mpr aw)
  obtain ⟨_,_,_,_,_,_,_,_,s⟩ := low
  obtain ⟨_,_,_,_,_,_,_,_,r⟩ := high
  exact left.trans ((sharp_actual_em_word_lift s r l h au ax
    (fun z zw => .inl ⟨rfl,fixed z zw⟩) ((sharp_actual_em_internal_frame_codes G l.2).symm ▸ cc)).trans
    right.symm)

/-- The original upper cut itself supports the padded grammar and the
condensation probe, without replacing its carrier by a realization. -/
theorem SharpEMRealizationTest.cross_domain (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (g : sharpEMCutFrame V A v W Q D F T) (p : V.Product V.omega V.omega P)
    (stock : sharpEMPaddedCodes V P (w 0)) (G : SharpEMGrammarAt V A w r) :
    SharpEMNameDomain V A w W ∧
      sharpClassSat V.mem (fun z => V.mem z W) w sharpEMCondensationProbe := by
  have level := sharp_actual_em_order_last g.1.2
  have lim := sharp_actual_em_forcing_tail_limit q.facts.mark q.tail q.hv
  obtain ⟨tr,slots,probe⟩ := sharp_actual_em_level_probe q.facts.bound q.facts.mark q.tail
    (.inl q.hv) level p stock G
  have ww : V.mem V.omega W := G.omega ▸ slots 1
  exact ⟨⟨tr,sharp_actual_em_limit_closure g.1.1 lim level ww,G.marked ▸ slots 8,ww,slots⟩,probe⟩

end IU13B2.Dyadic.InternalTree.Loom
