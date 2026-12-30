import IU13BMountNearDuoSheetRows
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

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree

open IU13B1.NativeGstar
variable {σ old args ξ base y₀ l Nxt raw Lab Space : M.obj}


namespace Near
variable {Small Low Ω Zero One Two Three Four Five Six Seven Var namedδ Raw EncName Vt : M.obj}
namespace Branch

namespace Duo
open Rule5.Frame Rule5.Frame.Uniform
variable {W₀ z₀ z₁ k₀ b₀ : M.obj}
namespace Sheet
variable {Catalog Table : M.obj}
theorem coimage
    (cmp : Rows e₁ νH k X d u τ w g h)
    (kw : M.mem k M.omega) (ta : M.mem τ ρ)
    (raised : Raised a₁ α ρ d T j f)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ) (ad : M.mem α δ)
    (raw : PlainRaw a₁ (M.succ k) p) (kd : M.mem K (M.app W d)) (wr : M.mem w (M.app W ρ))
    (small : M.mem y (M.power (M.app W α)))
    (read : ReadsUntil a₁ νH (M.succ k) ρ a C₀ y x J f) :
    ∃ R, Column M e₁.atoms.types p (M.app a₁.enc M.empty) K y R ∧
      M.mem R (M.app Tower θ) ∧
      (M.mem w (M.app f R) ↔ M.atPair (M.app a₁.sats νH) (fitted a₁ p K w) a) := by
  obtain ⟨P,reg⟩ := raised.region cf dt ad
  obtain ⟨R,col⟩ := make_column M e₁.atoms.types p (M.app a₁.enc M.empty) K y
  have sv := reg.src.trans
  have rx := (reg.inside a₁ (fun v vr => e₁.sub _ ((col v).mp vr).1))
  have dd := reg.inc.1.1.1 _ reg.small _ reg.past
  have low z (h : M.mem z (M.app W d)) := 
    (reg.src.trans _ reg.rank _ (reg.lev.mono reg.inc.1.1 (at_top _ _) dd _ h))
  have yx := (reg.src.trans _ reg.rank _
    ((reg.lev.2 _ (at_top _ _) _).mpr ⟨α,ad,(M.laws.power_spec _ _).mp small⟩))
  obtain ⟨pd,zd⟩ := raw.small dd reg.strong
  have eq := col.image reg.arrow sv reg.trans ((reg.inside a₁ e₁.sub))
    (low _ pd) (low _ zd) (low _ kd) yx rx
  rw [reg.fixed _ pd,reg.fixed _ zd,reg.fixed _ kd] at eq
  obtain ⟨t,L,lt,lang,pl⟩ := raw.locate reg.small reg.reg
    (reg.lev.mono reg.inc.1.1 (below_top reg.small) reg.past _ kd) wr
  exact ⟨R,col,rx,(eq w).trans ((and_iff_right (reg.enter cf ta (M.laws.infinity.1.2 _ kw) cmp.ready wr cmp.issued).1).trans (read.2 t lt L lang _ pl).1.symm)⟩


end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
