import SharpActualEMPullStep
import SharpActualEMDepthClosure
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ i j K W O Q C D E F S T : V.obj}
  {P H : V.obj → Prop}

/-- All tuple entries and both complete assignments already lie in the
smaller carrier pointwise. Closure transfers their least failures. -/
theorem sharp_actual_em_step_stable (G : SharpEMDecoder V)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A j W Q D F T)
    (ij : V.mem i j) (cl : sharpEMNegativeClosed G K W Q T)
    (ak : V.mem A K) (low : ∀ x, P x → V.mem x i) :
    sharpEMNegativeStep G A K O S P ↔ sharpEMNegativeStep G A W Q T P := by
  refine ⟨?_,sharp_actual_em_pull_step G f g ij cl (fun _ h => h)⟩
  obtain ⟨M,hist,last⟩ := sharp_actual_em_order_last f.1.2
  have seg := (sharp_actual_em_history_stages f.1.1 hist i
    ((V.mem_succ _ _).mpr (.inr rfl)) K last).2.2
  have ik : V.sub i K := fun x xi => (seg _ (ord_mem f.1.1 xi)).mpr xi
  intro step u pu n nw s t ls lt k kn down same a b am bm mv p d pc dc pd
  have small (v) (lv : sharpEMFrameLater V W P u n v) : sharpEMFrameLater V K P u n v :=
    ⟨⟨lv.1.1,fun h hn => ⟨ik _ (low _ (lv.2.1 _ hn).1),(lv.1.2 _ hn).2⟩⟩,lv.2⟩
  have sk := small _ ls
  have tk := small _ lt
  have both (h) (hw : V.mem h V.omega) : V.mem (V.app a h) K ∧ V.mem (V.app b h) K := by
    rcases mv _ hw with ⟨eq,fix⟩|⟨l,ln,la,lb⟩
    · have ha := fix.elim (fun e => e.symm ▸ ak)
        (fun hu => ik _ (f.1.1.1 _ (low _ pu) _ hu))
      exact ⟨ha,eq ▸ ha⟩
    · exact ⟨la ▸ (sk.1.2 _ ln).1,lb ▸ (tk.1.2 _ ln).1⟩
  have ma : V.Map a V.omega K := ⟨am.1,fun h hw => ⟨(both _ hw).1,(am.2 _ hw).2⟩⟩
  have mb : V.Map b V.omega K := ⟨bm.1,fun h hw => ⟨(both _ hw).2,(bm.2 _ hw).2⟩⟩
  have test := step u pu n nw s t sk tk k kn down same a b ma mb mv p d pc dc pd
  have graph (v) (vm : V.Map v V.omega K) :=
    exists_congr (sharp_actual_em_negative_graph G f g ij cl pc dc pd vm)
  exact (graph a ma).symm.trans (test.trans (graph b mb))

/-- Two adherent cuts give the same step test on common lower names.
A fresh cap in the original tail compares both cuts at once. -/
theorem sharp_actual_em_adherent_step (G : SharpEMDecoder V)
    (og : V.Ordinal γ) (ag : V.sub A γ)
    (tail : forcingTail V (sharpLiteralConstructible V A) H (fun z => z = A) γ)
    (hi : sharpEMAdherent V H i) (hj : sharpEMAdherent V H j)
    (f : sharpEMCutFrame V A i K O C E S) (g : sharpEMCutFrame V A j W Q D F T)
    (li : ∀ x, P x → V.mem x i) (lj : ∀ x, P x → V.mem x j) :
    sharpEMNegativeStep G A K O S P ↔ sharpEMNegativeStep G A W Q T P := by
  obtain ⟨t,ht,it,jt⟩ := sharp_actual_em_receiver_above_two
    (fun _ h => (tail.ord _ h).1) (sharp_actual_em_receiver_cofinal og tail.blocks) f.1.1 g.1.1
  obtain ⟨_,_,_,_,_,cut⟩ := sharp_actual_em_cut_at A (tail.ord _ ht).1
  have above (x) (h : sharpEMAdherent V H x) : V.mem γ x :=
    h.elim (fun h => (tail.ord _ h).2) (fun h => (sharp_actual_em_accum_ord tail h).2)
  have ak := (sharp_actual_em_history_mark ag f.1.1 (above _ hi)
    (sharp_actual_em_order_last f.1.2)).2.1
  have aw := (sharp_actual_em_history_mark ag g.1.1 (above _ hj)
    (sharp_actual_em_order_last g.1.2)).2.1
  have ic := sharp_actual_em_adherent_return G og ag tail hi (.inl ht) f cut it
  have jc := sharp_actual_em_adherent_return G og ag tail hj (.inl ht) g cut jt
  exact (sharp_actual_em_step_stable G f cut it ic ak li).trans
    (sharp_actual_em_step_stable G g cut jt jc aw lj).symm

end IU13B2.Dyadic.InternalTree.Loom
