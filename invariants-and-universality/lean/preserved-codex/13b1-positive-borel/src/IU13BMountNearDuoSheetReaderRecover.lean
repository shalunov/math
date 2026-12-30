import IU13BMountNearDuoSheetReaderReturns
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
namespace Reader
variable {H I Y J W' O E₀ I₀ flag want : M.obj}
theorem Returns.recover (path : Returns e₁ τ w R Z P f L)
    (power : M.mem (M.power a₁.codes) Z)
    (qw : M.mem q M.omega) (dd : M.mem d (M.app f δ))
    (ut : M.mem u (M.app f e₁.atoms.types)) (pb : M.atPair (M.app f e₁.payload) u B)
    (eq : u = Rule5.token M d q B) :
    M.mem d δ ∧ M.mem u e₁.atoms.types ∧ M.atPair e₁.atoms.domain u d ∧
    M.atPair e₁.atoms.arity u (M.succ q) ∧ M.atPair e₁.payload u B := by
  rw [path.still] at dd
  have m₀ := path.step
  have mp := image_map m₀.arrow m₀.source m₀.target m₀.types power m₀.pay e₁.pm
  have bc := power_sub_image m₀.arrow m₀.source m₀.target path.codes power (pair_domain mp pb).2
  have bound := (m₀.arrow.sub_iff m₀.source m₀.target m₀.types path.rank).mpr e₁.sub
  have high := path.sub _ (bound _ ut)
  subst u
  exact ⟨dd,e₁.tokens _ _ _ dd qw (fun _ h => path.codes_back _ (bc _ h)) high⟩

theorem Returns.name (path : Returns e₁ τ w R Z P f L) (names : ExactNames e₁)
    (power : M.mem (M.power a₁.codes) Z)
    (qw : M.mem q M.omega) (ut : M.mem u (M.app f e₁.atoms.types))
    (ud : M.atPair (M.app f e₁.atoms.domain) u d)
    (ua : M.atPair (M.app f e₁.atoms.arity) u (M.succ q))
    (pb : M.atPair (M.app f e₁.payload) u B) :
    u = Rule5.token M d q B := by
  have m₀ := path.step
  have om := a₁.stages.ordinals a₁.inc.1.1 (below_top m₀.below) _ m₀.strong.2.1
  have law := lift_issuedAs m₀.arrow m₀.source m₀.target (m₀.rank _ om)
    m₀.types m₀.dom m₀.arity m₀.pay (named_source m₀.source m₀.types names)
  rw [m₀.fixed _ om] at law
  have dx := (cell m₀.target (m₀.arrow.1.2 _ m₀.dom).1 ud).2
  obtain ⟨C,_,y,_,pc,rfl,eq⟩ := law u ut d dx ud q qw _ (M.laws.infinity.1.2 _ qw) rfl ua
  have mp := image_map m₀.arrow m₀.source m₀.target m₀.types power m₀.pay e₁.pm
  rw [(map_at mp pc).symm.trans (map_at mp pb)] at eq
  exact eq
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
