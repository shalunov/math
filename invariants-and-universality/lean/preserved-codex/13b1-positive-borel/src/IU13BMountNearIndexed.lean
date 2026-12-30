import IU13BMountSlotLift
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

include s tr in
theorem contained_slot (iw : V.mem i V.omega) :
    Single V Raw k X F N (fun _ _ g => V.mem (V.app g (V.succ i)) (V.app g V.empty))
      (fun j => V.mem j (V.succ (V.succ i))) := by
  have sw := V.laws.infinity.1.2 _ iw
  exact at_indices s tr (Rule5.Scope.ciMem 1 0) (V.laws.infinity.1.2 _ sw)
    (fun j => if j = 0 then V.empty else V.succ i) (by
      intro j
      split
      · exact zero_successor sw
      exact at_top _ _)

def SetFront (V : ZFCModel.{0}) (z q g : V.obj) :=
  ∀ i, V.mem i q → ∃ a b x, V.atPair g z a ∧ b = V.succ i ∧ V.atPair g b x ∧ V.mem x a

theorem setFront_iff (qw : V.mem q V.omega) (gm : V.Map g V.omega U) :
    SetFront V V.empty q g ↔ ∀ i, V.mem i q → V.mem (V.app g (V.succ i)) (V.app g V.empty) := by
  constructor
  · intro h i iq
    obtain ⟨a,_,x,ga,rfl,gx,t⟩ := h i iq
    rwa [map_at gm ga,map_at gm gx]
  exact fun h i iq => ⟨_,_,_,(gm.2 _ V.laws.infinity.1.1).2,rfl,
    (gm.2 _ (V.laws.infinity.1.2 _ (V.omega_ord.1 _ qw _ iq))).2,h _ iq⟩

def SetFrontAt (V : ZFCModel.{0}) (Ω z Raw k X F N q bound : V.obj) :=
  ∀ e n, Installed V Ω z Raw k e n → ∃ a m j, Installed V Ω z Raw k a m ∧
    V.sub n m ∧ Extends V e n a ∧ V.mem j m ∧
    ∀ E l, Installed V Ω z Raw k E l → Extends V a m E → ∀ U S, V.atPair X U S →
      ∀ r, V.mem r N → (∀ g, V.Map g Ω U → (V.atPair S (Rule5.Frame.packet V E k j r) g ↔ SetFront V z q g)) ∧
        ∀ t, V.mem t Ω → V.atPair F (Rule5.Frame.raw V E k j) t → V.mem t bound

theorem setFront_spec :
    V.D (fun v => ∃ b, b = V.succ (v 0) ∧
      SetFrontAt V (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 0) b) := by
  unfold SetFrontAt Installed Extends Rule5.Frame.edge SetFront
  repeat first | apply address_in | apply address_truth | apply address_free | apply D.succEq | apply D.atom | apply D.atPair | apply D.graph | apply D.sub | apply D.both | apply D.iff | apply D.imp | apply D.some | apply D.every

end Arena.Policies.NodeCode.Pattern
end IU13B1.Neeman
