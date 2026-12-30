import SharpActualEMCutoff
import SharpActualEMFrameBound
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 25000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ k i j v K W O Q C D E F S T w : V.obj}
  {P : V.obj → Prop} {G : SharpEMDecoder V}

structure SharpEMSearchBound (V : ZFCModel.{0}) (A γ k : V.obj) : Prop where
  ord : V.Ordinal k
  joint : sharpEMCutoff V A γ k
  frames : ∀ σ τ L R i, let w := sharpEMWordWitness V γ σ τ L R
    sharpEMWordPoint V A w i → ∀ G : SharpEMDecoder V,
      sharpEMReturns G A (sharpEMWordPoint V A w) ↔
        sharpEMReturns G A (fun j => sharpEMWordPoint V A w j ∧ V.mem j k)

theorem sharp_actual_em_search_bound (V : ZFCModel.{0}) (A γ : V.obj) :
    ∃ k, SharpEMSearchBound V A γ k := by
  obtain ⟨a,oa,all⟩ := sharp_actual_em_cutoff V A γ
  obtain ⟨b,ob,frm⟩ := sharp_actual_em_frame_bound V A γ
  rcases sharp_actual_em_receiver_compare oa ob with eq|ab|ba
  · subst b
    exact ⟨a,oa,all,frm⟩
  · exact ⟨b,ob,sharp_actual_em_cutoff_raise all (ob.1 _ ab),frm⟩
  refine ⟨a,oa,all,?_⟩
  intro σ τ L R i w pi G
  refine ⟨fun h u v pu pv => h u v pu.1 pv.1,?_⟩
  intro h
  apply (frm _ _ _ _ _ pi G).mpr
  exact fun u v pu pv => h u v ⟨pu.1,oa.1 _ ba _ pu.2⟩ ⟨pv.1,oa.1 _ ba _ pv.2⟩

/-- All returns on P below k can be tested against a single frame
above k. The selected cap may lie outside the supplied tail. -/
theorem SharpEMSearchBound.one_cap (bound : SharpEMSearchBound V A γ k)
    {σ τ L M R : V.obj}
    (facts : SharpEMCandidateFacts V A γ (sharpEMWordWitness V γ σ τ L M))
    (pv : sharpEMWordPoint V A (sharpEMWordWitness V γ σ τ L M) v)
    (kv : V.mem k v) (h : sharpEMCutFrame V A v W Q D F T)
    (rk : SharpEMLocalRanks G A v W Q T R) :
    sharpEMReturns G A (sharpEMWordPoint V A (sharpEMWordWitness V γ σ τ L M)) ↔
      ∀ i, sharpEMWordPoint V A (sharpEMWordWitness V γ σ τ L M) i → V.mem i k →
        ∀ c, V.mem (V.succ c) i → V.mem (V.app R (V.succ c)) (V.succ i) := by
  constructor
  · intro ok i pi ik
    obtain ⟨_,_,_,_,_,f⟩ := sharp_actual_em_cut_at A (facts.points i pi).1
    have iv := h.1.1.1 _ kv _ ik
    exact (rk.iff_successor f h iv (facts.points _ pi).2.2).mp
      (ok _ _ pi pv iv _ _ _ _ _ _ _ _ _ _ f h)
  intro test
  apply (bound.frames _ _ _ _ _ pv G).mpr
  intro i j pi pj ij K U O B C E S N Z Y f g
  have iv := h.1.1.1 _ kv _ pi.2
  have jv := h.1.1.1 _ kv _ pj.2
  have ic := (rk.iff_successor f h iv (facts.points _ pi.1).2.2).mpr (test _ pi.1 pi.2)
  have jc := (rk.iff_successor g h jv (facts.points _ pj.1).2.2).mpr (test _ pj.1 pj.2)
  exact (sharp_actual_em_depth_rows_agree G g h jv jc (sharp_actual_em_cut_sub f g ij) K).mpr ic

end IU13B2.Dyadic.InternalTree.Loom
