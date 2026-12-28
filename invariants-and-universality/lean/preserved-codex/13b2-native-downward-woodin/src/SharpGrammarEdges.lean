import SharpCodeEdges
import SharpCodeGrammar
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- Exact decoder on grammar-valid rooted records only. -/
theorem sharp_grammar_decoder (V : ZFCModel.{0}) (Tags Child Masks : V.obj) :
    ∃ P Codes Rank, V.Product V.omega V.omega P ∧ V.Map Rank Codes V.omega ∧
      (∀ c, V.mem c Codes ↔ ∃ e k i, V.Map e Tags (V.power P) ∧ V.Map k V.omega V.omega ∧
          V.mem i V.omega ∧ c = V.ordered (V.ordered e k) i ∧
          sharpParserRanks V Child e k ∧ sharpCodeGrammar V Tags Masks e) ∧
      (∀ tag, ∃ F, V.Rel Codes V.omega F (sharpRootRead V tag)) ∧
      (∀ tag, V.mem tag Child →
        ∃ F, V.Rel Codes Codes F (sharpChildRead V tag) ∧
          ∀ c d, V.mem c Codes → V.mem d Codes → V.atPair F c d →
            V.mem (V.app Rank d) (V.app Rank c)) := by
  obtain ⟨P,Codes,Rank,hP,rank,code,read⟩ := sharp_grammar_codes V Tags Child Masks
  refine ⟨P,Codes,Rank,hP,rank,code,?_,?_⟩
  · intro tag
    obtain ⟨F,table⟩ := V.relate Codes V.omega (V.env tag)
      (fun s => sharpRootRead V (s 2) (s 0) (s 1))
      (by unfold sharpRootRead sharpTagAt; int16410)
    exact ⟨F,table⟩
  · intro tag htag
    obtain ⟨F,table⟩ := V.relate Codes Codes (V.env tag)
      (fun s => sharpChildRead V (s 2) (s 0) (s 1))
      (by unfold sharpChildRead sharpTagAt; int16410)
    change V.Rel Codes Codes F (sharpChildRead V tag) at table
    refine ⟨F,table,?_⟩
    intro c d hc hd e
    obtain ⟨a,k,i,he,hk,hi,rc,w,grammar⟩ := (code _).mp hc
    obtain ⟨a',k',j,_,_,hj,rd,_,_⟩ := (code _).mp hd
    obtain ⟨b,l,u,v,_,rfl,q,s,edge⟩ := (table.2 _ _ hc hd).mp e
    obtain ⟨p,iu⟩ := ordered_inj (M := V) (rc.symm.trans q)
    obtain ⟨ab,kl⟩ := ordered_inj (M := V) p
    obtain ⟨_,jv⟩ := ordered_inj (M := V) (rd.symm.trans s)
    have hb : V.Map b Tags (V.power P) := ab ▸ he
    have hl : V.Map l V.omega V.omega := kl ▸ hk
    have hu : V.mem u V.omega := iu ▸ hi
    have hv : V.mem v V.omega := jv ▸ hj
    have wl : sharpParserRanks V Child b l := by
      rw [←ab,←kl]
      exact w
    have gl : sharpCodeGrammar V Tags Masks b := ab ▸ grammar
    rw [q,s,read b l u hb hl hu wl gl,read b l v hb hl hv wl gl]
    exact wl tag u v _ _ htag edge (hl.2 u hu).2 (hl.2 v hv).2

end IU13B2.Dyadic.InternalTree.Loom
