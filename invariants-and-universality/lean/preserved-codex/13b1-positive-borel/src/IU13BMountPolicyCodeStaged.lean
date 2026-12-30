import IU13BMountPolicyCodeHeldMark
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

def shiftedAtoms (e₁ : Equipped a₁ Tree Subtype High Cap) (f : M.obj) : GStarAtoms M :=
  ⟨M.app f e₁.atoms.X, M.app f e₁.atoms.types, M.app f e₁.atoms.arity,
    M.app f e₁.atoms.domain, M.app f e₁.atoms.elastic, M.app f e₁.atoms.root,
    M.app f e₁.atoms.exceeds, M.app f e₁.atoms.subtype, M.app f e₁.atoms.high,
    M.app f e₁.atoms.cap, ActualPayloadNode M (M.app f e₁.payload) (M.app f a₁.marks)⟩

def shiftAnswer (M : ZFCModel.{0}) (f : M.obj) (r : GStarRound M) (w : M.obj) : GStarRound M :=
  {r with u := M.app f r.u, w := w, x := M.empty}

def packArena (e₁ : Equipped a₁ Tree Subtype High Cap) (U : M.obj) :=
  M.ordered U (M.ordered (M.ordered (M.power a₁.codes) a₁.marks)
    (M.ordered (M.ordered e₁.atoms.high e₁.atoms.cap)
      (M.ordered (M.ordered e₁.atoms.elastic e₁.atoms.root)
        (M.ordered e₁.atoms.exceeds e₁.atoms.subtype))))

structure Staged (e₁ : Equipped a₁ Tree Subtype High Cap) (U α ρ d T j f μ V P' f' τ w : M.obj)
    (r : GStarRound M) : Prop where
  held : Envelope a₁ α ρ d T j f (packArena e₁ U) μ V P' f'
  keeps : M.mem U (M.app V μ)
  entry : Entered e₁ f' τ (M.succ r.k) w
  domain : M.mem τ (M.app f' d)
  high : M.atPair (M.app f' e₁.atoms.high) w (M.succ r.k)
  cap : M.atPair (M.app f' e₁.atoms.cap) w (M.succ r.k)
  root : (shiftedAtoms e₁ f').node w M.empty M.empty
  current : (shiftedAtoms e₁ f').node w r.s r.t

variable {r₁ : GStarRound M}

theorem Staged.answer (h : Staged e₁ U α ρ d T j f μ V P' f' τ w r₁) :
    GStarI (shiftedAtoms e₁ f') (shiftAnswer M f' r₁ w) ↔
      M.atPair (M.app f' e₁.atoms.subtype) w (M.app f' r₁.u) :=
  ⟨fun z => z.2.2.1,fun z => ⟨h.entry.1,h.entry.2.2.1,z,h.high,h.cap⟩⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
