import IU13BMountWitnessActivate
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

theorem forces (e : Equipped a₀ Tree Subtype High Cap)
    (kw : M.mem k M.omega) (wt : M.mem w e.atoms.types)
    (ua : M.atPair e.atoms.arity u (M.succ (M.succ k)))
    (wf : M.mem (fitted a₀ p (key a₀ (M.succ k)) w) (M.app e.payload u))
    (kd : M.mem (M.ordered (key a₀ (M.succ k)) w) (M.app W δ))
    (across : AcrossRanks a₀ (M.succ k) p query) :
    Repeats M M.omega Tower a₀.sats e.lang e.payload δ θ e.atoms.arity w u := by
  intro l q n α β V S C B g lw eq en ar at₀ da be rank sat lang pay mg tru
  subst q n β
  have one := M.laws.infinity.1.2
  have inner := M.succ_inj (one _ lw) (one _ kw) ((map_at e.ar ar).symm.trans (map_at e.ar ua))
  have lk := M.succ_inj lw kw inner
  subst l
  obtain ⟨_,tm⟩ := a₀.lev.1
  rw [←map_at tm rank] at mg
  rw [←map_at a₀.satMap sat,←map_at e.pm pay] at tru
  have bt := rank_succ_le a₀.ord at₀
  have ans := (across.2 _ bt (below_top da) _ kd _ mg).mp (((tru _).mp wf).2)
  exact copy_test bt da kw wt mg ans

end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
