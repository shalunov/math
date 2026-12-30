import SharpActualEMCrossCarrier
import SharpActualEMCrossFirst
import SharpActualEMCrossBoundary
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {A γ k v σ L Y i j K O C E S W Q D F T a b c d U Z N P
  R n s t l p y x u : V.obj} {H : V.obj → Prop} {G : SharpEMDecoder V}

/-- Start with just the fixed mark and the ordinals below b. The two
outer carriers are a genuine realizing cap and the designated cut.
Transfer back to K uses the previously proved local closure. -/
theorem SharpEMRealizationTest.cross_segment (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (iy : V.mem i Y) (f : sharpEMCutFrame V A i K O C E S)
    (cut : sharpEMCutFrame V A v W Q D F T)
    (low : sharpEMRealizingLevel V A γ σ σ L L i u U)
    (bi : V.sub b i) (old : sharpEMCrossSegment V A K G.C S T b) :
    ∃ N, SharpEMCrossCommon V A U W N ∧ V.sub b N ∧
      ∀ a, V.Map a V.omega K → (∀ h, V.mem h V.omega → V.mem (V.app a h) N) →
        ∀ c, V.mem c G.C → (V.atPair S c a ↔ V.atPair T c a) := by
  obtain ⟨_,_,_,_,l⟩ := low.cut
  obtain ⟨_,ak,ik,_⟩ := sharp_actual_em_history_mark q.facts.mark f.1.1 (q.ord iy).2.1
    (sharp_actual_em_order_last f.1.2)
  have ku := sharp_actual_em_cut_sub f l low.height.2.1
  have kw := sharp_actual_em_cut_sub f cut (q.ord iy).2.2.1
  have here (a) (am : V.Map a V.omega K) (c) (cc : V.mem c G.C) :=
    q.local_truth G low f l c a ((sharp_actual_em_internal_frame_codes G f.2).symm ▸ cc)
      ((sharp_actual_em_cut_stock f _).mpr am)
  obtain ⟨R,r⟩ := V.relate U W (push A (V.env b))
    (fun s => s 0 = s 1 ∧ (s 0 = s 2 ∨ V.mem (s 0) (s 3))) (by int16410)
  change V.Rel U W R (fun x y => x = y ∧ (x = A ∨ V.mem x b)) at r
  obtain ⟨right,left⟩ := q.cross_carriers cut
  obtain ⟨N,h,inc,over⟩ := sharp_actual_em_cross_common G l.2 cut.2 (left _ _ _ low)
    right r ⟨rfl,.inl rfl⟩ (by
      intro a z am zm row c cc
      have both (m) (mw : V.mem m V.omega) :=
        (r.2 _ _ (am.2 _ mw).1 (zm.2 _ mw).1).mp (row m mw)
      have narrow : V.Map a V.omega K := by
        refine ⟨am.1,fun m mw => ⟨?_,(am.2 _ mw).2⟩⟩
        exact (both _ mw).2.elim (fun e => e.symm ▸ ak) (fun h => ik _ (bi _ h))
      have eq : a = z := V.map_ext (sharp_em_map_widen narrow kw) zm
        (fun m mw => (both m mw).1)
      subst z
      exact (here _ narrow _ cc).symm.trans (old _ narrow (fun m mw => (both m mw).2) _ cc))
  refine ⟨_,h,fun x xb => inc _ (ku _ (ik _ (bi _ xb))) (kw _ (ik _ (bi _ xb)))
    ⟨rfl,.inr xb⟩,?_⟩
  intro a am all c cc
  exact (here _ am _ cc).trans (over a a (sharp_em_map_widen am ku) (sharp_em_map_widen am kw)
    (fun m mw => .inr ⟨rfl,all _ mw⟩) _ cc)

end IU13B2.Dyadic.InternalTree.Loom
