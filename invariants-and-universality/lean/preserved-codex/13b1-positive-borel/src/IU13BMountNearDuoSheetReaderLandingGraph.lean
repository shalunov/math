import IU13BMountNearDuoSheetReaderCarrierUnique
import IU13BMountNearDuoSheetReaderCodeArrow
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
variable {τ₀ w₀ models labels N : M.obj} {r₂ r₃ : Loom.GStarRound M}

def LandingGraph (M : ZFCModel.{0}) (X P C j d ρ N g : M.obj) :=
  ∃ I J E F T R G, M.Product d d I ∧ M.Product ρ ρ J ∧
    SliceTable M C P j d ρ E ∧ SliceTable M C P j I J F ∧
    Carrier M X d ρ E F T R N G ∧ Constants M X d G M.omega N g

theorem Landed.graph (a : Landed M X P C Y j d ρ K l t L N g) :
    LandingGraph M X P C j d ρ N g := by
  obtain ⟨I,J,_,_,E,F,_,_,T,R,G,_,_,_,_,kit,_,_,_,plane,co⟩ := a.records
  exact ⟨I,J,E,F,T,R,G,kit.sq,kit.sq',kit.unary,kit.pair,plane.toCarrier,co⟩

theorem LandingGraph.unique {N' g' : M.obj} (a : LandingGraph M X P C j d ρ N g)
    (b : LandingGraph M X P C j d ρ N' g') : N = N' ∧ g = g' := by
  obtain ⟨I,J,E,F,T,R,G,sq,big,call,pair,s,c⟩ := a
  obtain ⟨I',J',E',F',T',R',G',sq',big',call',pair',s',c'⟩ := b
  have eq : I = I' := M.laws.ext _ _ fun _ => (sq _).trans (sq' _).symm
  have eq' : J = J' := M.laws.ext _ _ fun _ => (big _).trans (big' _).symm
  subst I' J'
  have ee := call.unique call'
  have ef := pair.unique pair'
  subst E' F'
  obtain ⟨rfl,rfl⟩ := same_collapse s s'
  exact ⟨rfl,same_constants s.map c c'⟩

theorem code_omega_constants (ok : DefaultEmpty M) (Q κ G P i : Nat) :
    CodeWith M (fun q => Constants M (q Q) (q κ) (q G) M.omega (q P) (q i)) := by
  have test : CodeWith M (fun q => constantsParts M (q Q) (q κ) (q G) M.omega (q P) (q i)) := by
    unfold constantsParts FixedImage
    playcode ok
  exact test.congr fun _ => ⟨fun ⟨h0,h1⟩ => ⟨h0,h1⟩,fun c => ⟨c.map,c.values⟩⟩

theorem code_landing (ok : DefaultEmpty M) (X P C j d ρ N g : Nat) :
    CodeWith M (fun q => LandingGraph M (q X) (q P) (q C) (q j) (q d) (q ρ) (q N) (q g)) := by
  unfold LandingGraph Sets.Product
  playcode ok
  all_goals first | apply code_slice_table ok | apply code_carrier ok | apply code_omega_constants ok
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
