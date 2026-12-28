import SharpCodeDecode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {Codes Rank : V.obj}

def sharpRootRead (V : ZFCModel.{0}) (tag c j : V.obj) : Prop :=
  ∃ e k i g, g = V.ordered e k ∧ c = V.ordered g i ∧ sharpTagAt V e tag i j

def sharpChildRead (V : ZFCModel.{0}) (tag c d : V.obj) : Prop :=
  ∃ e k i j g, g = V.ordered e k ∧ c = V.ordered g i ∧ d = V.ordered g j ∧
    sharpTagAt V e tag i j

/-- The actual bounded decoder code tables: operands read natural
variable indices; connective children keep the same parser record and
change only the root. The exported decrease really follows from
parser rejection, not a supplied decrease of these new graphs. -/
theorem sharp_full_decoder (V : ZFCModel.{0}) (Tags Child : V.obj) :
    ∃ Codes Rank, V.Map Rank Codes V.omega ∧
      (∀ tag, ∃ F, V.Rel Codes V.omega F (sharpRootRead V tag)) ∧
      (∀ tag, V.mem tag Child →
        ∃ F, V.Rel Codes Codes F (sharpChildRead V tag) ∧
          ∀ c d, V.mem c Codes → V.mem d Codes → V.atPair F c d →
            V.mem (V.app Rank d) (V.app Rank c)) := by
  obtain ⟨P,Codes,Rank,_,rank,code,read⟩ := sharp_ranked_code_universe V Tags Child
  refine ⟨Codes,Rank,rank,?_,?_⟩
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
    obtain ⟨a,k,i,he,hk,hi,rc,w⟩ := (code _).mp hc
    obtain ⟨a',k',j,_,_,hj,rd,_⟩ := (code _).mp hd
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
    rw [q,s,read b l u hb hl hu wl,read b l v hb hl hv wl]
    exact wl tag u v _ _ htag edge (hl.2 u hu).2 (hl.2 v hv).2

end IU13B2.Dyadic.InternalTree.Loom
