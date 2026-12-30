import IU13BMountNearGround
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


theorem image_column
    (env : Envelope a₁ α ρ τ T j f U μ V P' f')
    (reg : Regional M δ W (M.app Tower θ) P τ ρ f)
    (ad : M.mem α δ)
    (rawC : PlainRaw a₁ p c) (kt : M.mem K (M.app W τ)) (vr : M.mem v (M.app W ρ))
    (small : M.mem y (M.power (M.app W α)))
    (test : ReadsUntil a₁ η p ρ a C₀ y x J f')
    (col : Column M (M.app W τ) c (M.app a₁.enc M.empty) K y R) :
    M.mem R (M.app V μ) ∧
    (M.mem v (M.app f' R) ↔ M.atPair (M.app a₁.sats η) (fitted a₁ c K v) a) := by
  have sv := env.lev.trans env.cf.1.1 (at_top _ _)
  have td := reg.inc.1.1.1 _ reg.small _ reg.past
  have smallT := reg.lev.mono reg.inc.1.1 (at_top _ _) td
  have tx := reg.inside a₁ smallT
  have vx : M.mem v (M.app f' (M.app W τ)) := by
    rw [←env.eq _ tx]
    exact reg.large _ vr
  have rx := env.includes _ (reg.inside a₁ (A := R) (fun w wr => smallT _ ((col w).mp wr).1))
  have low z (h : M.mem z (M.app W τ)) := env.includes _ (reg.src.trans _ tx _ h)
  have yx := env.includes _ (reg.src.trans _ reg.rank _
    ((reg.lev.2 _ (at_top _ _) _).mpr ⟨α,ad,(M.laws.power_spec _ _).mp small⟩))
  obtain ⟨cd,zd⟩ := rawC.small td reg.strong
  have eq := col.image env.arrow sv env.trans (env.includes _ tx)
    (low _ cd) (low _ zd) (low _ kt) yx rx
  rw [env.fixed reg cd,env.fixed reg zd,env.fixed reg kt] at eq
  obtain ⟨t,L,lt,lang,pl⟩ := rawC.locate reg.small reg.reg
    (reg.lev.mono reg.inc.1.1 (below_top reg.small) reg.past _ kt) vr
  exact ⟨rx,(eq v).trans ((and_iff_right vx).trans (test.2 t lt L lang _ pl).1.symm)⟩

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
