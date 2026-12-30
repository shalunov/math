import IU13BMountPatternTranslate
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Frame.Uniform IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Pattern
set_option maxHeartbeats 37000000
set_option maxRecDepth 16000
variable {V : ZFCModel.{0}} {P Raw k X F N Var Global : V.obj}
variable {T T' : V.obj → V.obj → V.obj → Prop} {D D' : V.obj → Prop}

variable {q d e i j m a g U f x z y h r w Ω S : V.obj}
variable (s : Stock V P Raw k X F N Var Global)
variable (tr : ∀ U S, V.atPair X U S → V.isTrans U)
variable (large : ∀ U S, V.atPair X U S → V.sub V.omega U)

def IndexAt (V : ZFCModel.{0}) (Ω z one Raw k X F N i : V.obj) :=
  ∀ e n, Installed V Ω z Raw k e n → ∃ a m j, Installed V Ω z Raw k a m ∧
    V.sub n m ∧ Extends V e n a ∧ V.mem j m ∧
    ∀ E l, Installed V Ω z Raw k E l → Extends V a m E → ∀ U S, V.atPair X U S →
      ∀ r, V.mem r N → (∀ g, V.Map g Ω U → (V.atPair S (Rule5.Frame.packet V E k j r) g ↔ V.atPair g z i)) ∧
        ∀ t, V.mem t Ω → V.atPair F (Rule5.Frame.raw V E k j) t → V.mem t one

theorem index_spec :
    V.D (fun v => IndexAt V (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 0)) := by
  unfold IndexAt Installed Extends Rule5.Frame.edge
  repeat first | apply address_in | apply address_truth | apply address_free | apply D.atom | apply D.atPair | apply D.graph | apply D.sub | apply D.both | apply D.iff | apply D.imp | apply D.some | apply D.every

theorem index_iff : IndexAt V V.omega V.empty V.one Raw k X F N i ↔ Number V Raw k X F N i := by
  have val (U g : V.obj) (gm : V.Map g V.omega U) : V.atPair g V.empty i ↔ V.app g V.empty = i :=
    ⟨map_at gm,fun eq => eq ▸ (gm.2 _ V.laws.infinity.1.1).2⟩
  constructor
  · intro a e n en
    obtain ⟨b,m,j,h,t,u,v,read⟩ := a e n en
    refine ⟨b,m,j,h,t,u,v,fun E l w ex U S us r rn => ?_⟩
    obtain ⟨sat,free⟩ := read _ _ w ex _ _ us _ rn
    exact ⟨fun g gm => (sat _ gm).trans (val U g gm),free⟩
  intro a e n en
  obtain ⟨b,m,j,h,t,u,v,read⟩ := a e n en
  refine ⟨b,m,j,h,t,u,v,fun E l w ex U S us r rn => ?_⟩
  obtain ⟨sat,free⟩ := read _ _ w ex _ _ us _ rn
  exact ⟨fun g gm => (sat _ gm).trans (val U g gm).symm,free⟩

include s tr large in
theorem all_indices (iw : V.mem i V.omega) : Number V Raw k X F N i := by
  let pars := push V.omega (push V.empty (push V.one (push Raw (push k (push X (push F (V.env N)))))))
  apply index_iff.mp
  exact V.induct pars _ index_spec (index_iff.mpr (bottom_index s tr))
    (fun _ nw h => index_iff.mpr (next_index s tr large nw (index_iff.mp h))) _ iw

end Arena.Policies.NodeCode.Pattern
end IU13B1.Neeman
