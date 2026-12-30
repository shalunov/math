import IU13BMountNearBounded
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

theorem power_sub_image (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (cx : M.mem C X) (px : M.mem (M.power C) X) (bp : M.mem B (M.app f (M.power C))) :
    M.sub B (M.app f C) := by
  have law : ∀ b, M.mem b (M.power C) → M.sub b C := fun _ h => (M.laws.power_spec _ _).mp h
  have up : ∀ b, M.mem b (M.app f (M.power C)) → M.sub b (M.app f C) :=
    (transport_local (Scope.ciBall 0 (Scope.ciSub 0 2)) el tx tp
      1 (fun _ => M.power C) cx (fun _ _ => px)).mp law
  exact up B bp

theorem return_token (env : Envelope a₁ α ρ τ T j f U μ V P' f')
    (reg : Regional M δ W (M.app Tower θ) P τ ρ f) (ad : M.mem α δ)
    (cf : M.Cofinality θ θ) (qw : M.mem q M.omega) (dd : M.mem d (M.app f' δ))
    (wt : M.mem w (M.app f' e₁.atoms.types)) (pb : M.atPair (M.app f' e₁.payload) w B)
    (eq : w = Rule5.token M d q B) :
    M.mem d δ ∧ M.mem w e₁.atoms.types ∧ M.atPair e₁.atoms.domain w d ∧
    M.atPair e₁.atoms.arity w (M.succ q) ∧ M.atPair e₁.payload w B := by
  obtain ⟨fix,sub⟩ := delta env reg ad
  rw [fix] at dd
  have tr := env.lev.trans env.cf.1.1 (at_top _ _)
  obtain ⟨_,cx,sx,_,_,px,_⟩ := reg.tables e₁ cf
  have pw := Envelope.power_code env reg
  have mp := image_map env.arrow tr env.trans (env.includes _ sx) pw (env.includes _ px) e₁.pm
  have bc := power_sub_image env.arrow tr env.trans (env.includes _ cx) pw (pair_domain mp pb).2
  have codes := codes_back env reg ad
  have bound := (env.arrow.sub_iff tr env.trans (env.includes _ sx) (env.includes _ reg.rank)).mpr e₁.sub
  have high := sub _ (bound _ wt)
  subst w
  exact ⟨dd,e₁.tokens _ _ _ dd qw (fun _ h => codes _ (bc _ h)) high⟩

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
