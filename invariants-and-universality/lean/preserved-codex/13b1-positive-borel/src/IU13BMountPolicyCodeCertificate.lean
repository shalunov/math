import IU13BMountPolicyCodeBoundQuery
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
namespace Policies
variable {b : GStarAtoms M} {d₀ : Book M}
variable {J K O V I E G L N Y Z X R₀ χ Γ W₀ P₀ X₀ B₀ U₀ V₀ A₀ : M.obj}
variable {Payload Marks rankX Clock append raw ii typ start act pos after pre : M.obj}
variable {k i j u s m a' c h' p' z' x' t' : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 30000000

open IU13B1.RankClock IU13B1.RankClock.Rule5.Frame IU13B1.RankClock.Rule5.Frame.Uniform
namespace NodeCode
variable {Prod Raw Idx Window Free Nm Var Global q α β key : M.obj}

open Rule5.HistoryMark Rule5.Scope
variable {EncName Pool Names namedδ Par Codes FF EL ER ML MR Mk Fl Fr Bdy Sats Tower θ Sat mark : M.obj}

variable {νL : M.obj}

variable {Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par}

variable {e : Equipped a₀ Tree Subtype High Cap}

variable {Worlds νH τ ξ ψ : M.obj}

open Rule5.Scope
variable {PS PR B' D' : M.obj}

variable {C₀ Low Small t₃ t₄ t₅ t₆ t₇ : M.obj}

open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll

variable {Signed Lq v : M.obj}

variable {i₀ α₀ K₀ R' Y' j₀ E' F' H' l₀ r' : M.obj}

variable {ρ i' a'₀ r₀ f₀ t₀ T' G' Y₀ U' j' : M.obj}

variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) Par}
variable {e₁ : Equipped a₁ Tree Subtype High Cap}
variable (reg : Regional M δ W (M.app Tower θ) P d ρ f)

variable {μ f' z₀ P' : M.obj}

variable {r₁ : GStarRound M}

def Screen (e₁ : Equipped a₁ Tree Subtype High Cap)
    (Q : LocalQuery) (β q K g R : M.obj) :=
  ∀ v, M.mem v R → M.mem v e₁.atoms.types ∧
    PacksFront M (M.app Tower β) δ (M.ordered K v) q g Q

theorem Staged.screen {RQ : LocalQuery}
    (stage : Staged e₁ U α ρ d T j f μ V P' f' τ w r₁)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ) (ad : M.mem α δ)
    (bt : M.mem (M.succ νH) (M.succ θ)) (db : M.mem δ νH)
    (wr : M.mem w (M.app W ρ))
    (trans : Transport a₁ νH g (M.succ r₁.k) d i α E P T c j a C₀ y C B x J)
    (read : ReadsUntil a₁ νH (M.succ r₁.k) ρ a C₀ y x J f')
    (full : AcrossRanks a₁ (M.succ r₁.k) p RQ) (kd : M.mem K (M.app W d)) :
    ∃ R, M.mem R (M.app V μ) ∧ Column M e₁.atoms.types p (M.app a₁.enc M.empty) K y R ∧
      Screen e₁ RQ νH (M.succ r₁.k) K a R ∧
      (∀ v, M.mem v R → M.mem v (M.app W d)) ∧
      (M.mem w (M.app f' R) ↔ PacksFront M (M.app Tower νH) δ (M.ordered K w) (M.succ r₁.k) a RQ) := by
  obtain ⟨P₀,reg⟩ := stage.held.original.region cf dt ad
  have dd := reg.inc.1.1.1 _ reg.small _ reg.past
  have bθ := below_top (below_le a₁.ord bt (at_top _ _))
  obtain ⟨R,col,rm,image⟩ := stage.column cf dt ad full.1 kd wr trans.lower.oldBound read
  have low v (h : M.mem v R) := col.query full trans.lower.oldLanguage bθ db dd trans.lower.padded.1 trans.lower.oldTruth kd h
  exact ⟨R,rm,col,(fun _ h => ⟨(low _ h).1,(low _ h).2.2⟩),fun _ h => (low _ h).2.1,
    image.trans (full.lift bθ db trans.lower.padded.1 (a₁.stages.mono a₁.inc.1.1 (at_top _ _) dd _ kd)
      (a₁.stages.mono a₁.inc.1.1 (at_top _ _) reg.small _ wr))⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
