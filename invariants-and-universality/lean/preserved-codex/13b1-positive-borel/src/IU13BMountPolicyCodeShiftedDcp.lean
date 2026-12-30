import IU13BMountPolicyCodeAllFree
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

def DcpAt (e₁ : Equipped a₁ Tree Subtype High Cap) (f x u d k : M.obj) :=
  M.mem (M.app f x) (M.app f e₁.atoms.types) ∧
  M.atPair (M.app f e₁.atoms.domain) (M.app f x) (M.app f d) ∧
  M.atPair (M.app f e₁.atoms.arity) (M.app f x) (M.succ k) ∧
  M.Map (M.app f e₁.payload) (M.app f e₁.atoms.types) (M.app f (M.power a₁.codes)) ∧
  M.app (M.app f e₁.payload) (M.app f x) = M.app f (M.app e₁.payload x) ∧
  M.app (M.app f e₁.payload) (M.app f u) = M.app f (M.app e₁.payload u) ∧
  ∀ p, M.mem p (M.app (M.app f e₁.payload) (M.app f x)) ↔
    M.mem p (M.app (M.app f e₁.payload) (M.app f u)) ∧ Rule5FreeInPrefix M (M.app f a₁.free) p (M.succ k)

theorem Staged.dcp (stage : Staged e₁ (M.ordered a₁.free U) α ρ d T j f μ V P' f' τ w r₁)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ) (ad : M.mem α δ)
    (cmp : OddComparison e₁ νH r₁.k X r₁.s r₁.t r₁.u d x τ w g h)
    (kw : M.mem r₁.k M.omega) (ut : M.mem r₁.u e₁.atoms.types) :
    DcpAt e₁ f' x r₁.u d r₁.k := by
  have env := stage.held
  obtain ⟨P,reg⟩ := env.original.region cf dt ad
  have tr := env.lev.trans env.cf.1.1 (at_top _ _)
  have fx := (ordered_parts tr stage.keeps).1
  have keep := env.keeps
  unfold packArena at keep
  have cx := (ordered_parts tr (ordered_parts tr (ordered_parts tr keep).2).1).1
  obtain ⟨_,_,sz,dz,az,pz,_⟩ := reg.tables e₁ cf
  have map := RankSets.elementary_literal_map_image env.arrow tr env.trans
    (env.includes _ sz) cx (env.includes _ pz) e₁.pm
  have atB v (vt : M.mem v e₁.atoms.types) :=
    map_at map (env.arrow.atPair tr env.trans (env.includes _ pz) (e₁.pm.2 _ vt).2)
  have qw := M.laws.infinity.1.2 _ kw
  have qx := env.includes _ (reg.src.trans _ reg.src.nat _ qw)
  have ix := tr _ cx _ (e₁.pm.2 _ cmp.shortMem).1
  have iu := tr _ cx _ (e₁.pm.2 _ ut).1
  have test := all_free env.arrow tr env.trans fx qx iu ix cmp.cut
  have ar := env.arrow.atPair tr env.trans (env.includes _ az) cmp.shortArity
  rw [env.natural reg qw] at test ar
  have xx := tr _ (env.includes _ sz) _ cmp.shortMem
  refine ⟨?_,env.arrow.atPair tr env.trans (env.includes _ dz) cmp.shortDom,ar,
    map,atB _ cmp.shortMem,atB _ ut,?_⟩
  · exact (env.arrow.mem_iff xx (env.includes _ sz)).mpr cmp.shortMem
  rw [atB _ cmp.shortMem,atB _ ut]
  exact test

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
