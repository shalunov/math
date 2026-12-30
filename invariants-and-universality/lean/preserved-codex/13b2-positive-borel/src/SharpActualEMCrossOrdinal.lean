import SharpActualEMCrossSegment
import SharpActualEMCrossVerticalRank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {A γ k v σ L Y i j K O C E S W Q D F T a b c d U Z N P
  R n s t l p y x u : V.obj} {H : V.obj → Prop} {G : SharpEMDecoder V}

/-- No loss in reducing the complete vertical test to parameters
consisting of A and ordinals strictly below i. -/
theorem SharpEMRealizationTest.cross_ordinal (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (iy : V.mem i Y) (f : sharpEMCutFrame V A i K O C E S)
    (cut : sharpEMCutFrame V A v W Q D F T) :
    sharpEMNegativeClosed G K W Q T ↔ sharpEMCrossSegment V A K G.C S T i := by
  rw [sharp_actual_em_negative_closed_iff G f cut (q.ord iy).2.2.1]
  constructor
  · intro good a am _ c cc
    exact good _ _ ((sharp_actual_em_internal_frame_codes G f.2).symm ▸ cc)
      ((sharp_actual_em_cut_stock f _).mpr am)
  intro old c a cc ae
  obtain ⟨_,_,_,low⟩ := q.realizes _ iy
  obtain ⟨N,h,sub,read⟩ := q.cross_segment G iy f cut low (fun _ e => e) old
  have kn := h.levels i K f.1.1 sub (sharp_actual_em_order_last f.1.2)
  have am := (sharp_actual_em_cut_stock f _).mp ae
  exact read a am (fun _ hw => kn _ (am.2 _ hw).1) c
    ((sharp_actual_em_internal_frame_codes G f.2) ▸ cc)

/-- At the first new ordinal b, every realizing cap yields a common
closed alphabet, containing the entire marked history through b.
This is pointwise in the cap, with one and the same b. -/
def sharpEMCrossBreak (G : SharpEMDecoder V) (A γ σ L i K S W T : V.obj) :=
  ∃ b, V.mem b i ∧ V.mem γ b ∧ V.mem V.omega b ∧
    (¬ ∃ e, V.mem e b ∧ b = V.succ e) ∧
    sharpEMCrossSegment V A K G.C S T b ∧ ¬ sharpEMCrossSegment V A K G.C S T (V.succ b) ∧
    ∀ u U, sharpEMRealizingLevel V A γ σ σ L L i u U →
      ∃ N, SharpEMCrossCommon V A U W N ∧ V.sub b N ∧ ¬ V.mem b N ∧
        ∀ a, V.Map a V.omega K → (∀ h, V.mem h V.omega → V.mem (V.app a h) N) →
          ∀ c, V.mem c G.C → (V.atPair S c a ↔ V.atPair T c a)

theorem SharpEMRealizationTest.cross_break (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (iy : V.mem i Y) (f : sharpEMCutFrame V A i K O C E S)
    (cut : sharpEMCutFrame V A v W Q D F T) :
    ¬ sharpEMNegativeClosed G K W Q T ↔ sharpEMCrossBreak G A γ σ L i K S W T := by
  rw [q.cross_ordinal G iy f cut]
  obtain ⟨oi,gi,iv,_⟩ := q.ord iy
  constructor
  · intro bad
    have ak := (sharp_actual_em_history_mark q.facts.mark oi gi (sharp_actual_em_order_last f.1.2)).2.1
    have kw := sharp_actual_em_cut_sub f cut iv
    obtain ⟨b,bi,gb,old,fail⟩ := sharp_actual_em_cross_first G f.2 cut.2 kw ak oi gi
      (fun _ am row _ => q.cross_fixed G iy f cut am row) bad
    have omitted (u U) (low : sharpEMRealizingLevel V A γ σ σ L L i u U) :
        ∃ N, SharpEMCrossCommon V A U W N ∧ V.sub b N ∧ ¬ V.mem b N ∧
          ∀ a, V.Map a V.omega K → (∀ h, V.mem h V.omega → V.mem (V.app a h) N) →
            ∀ c, V.mem c G.C → (V.atPair S c a ↔ V.atPair T c a) := by
      obtain ⟨N,h,bn,read⟩ := q.cross_segment G iy f cut low (oi.1 _ bi) old
      refine ⟨_,h,bn,?_,read⟩
      intro hit
      apply fail
      intro a am row
      refine read a am ?_
      intro l lw
      rcases row l lw with e|e
      · exact e.symm ▸ h.mark
      exact ((V.mem_succ _ _).mp e).elim (bn _) (fun eq => eq.symm ▸ hit)
    obtain ⟨_,_,_,low⟩ := q.realizes _ iy
    obtain ⟨_,h,bn,out,_⟩ := omitted _ _ low
    obtain ⟨wb,lim⟩ := sharp_actual_em_cross_limit h.cl h.nat h.omega (ord_mem oi bi) gb bn out
    exact ⟨b,bi,gb,wb,lim,old,fail,omitted⟩
  rintro ⟨b,bi,_,_,_,_,fail,_⟩ good
  apply fail
  intro a am row
  refine good _ am ?_
  intro l lw
  exact (row _ lw).imp_right fun e => ((V.mem_succ _ _).mp e).elim
    (oi.1 _ bi _) (fun eq => eq.symm ▸ bi)

end IU13B2.Dyadic.InternalTree.Loom
