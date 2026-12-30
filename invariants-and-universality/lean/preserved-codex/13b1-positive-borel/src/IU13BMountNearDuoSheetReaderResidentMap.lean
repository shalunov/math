import IU13BMountNearDuoSheetReaderRegularFall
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
variable {Λ Ψ Δ Ξ Φ Φ' Ω' Υ P₀ Q X₀ Y₀ A₀ B₀ Q₀ W₁ R₀ U₀ V₀ Y' : M.obj}


variable {π : M.obj}
open Rule5.Scope

theorem local_map (ok : DefaultEmpty M) (s : LocalStage M P)
    (dp : M.mem D P) (jp : M.mem j P) (m : M.Map g D P)
    (n : M.Map j D M.omega) (inj : M.InjOn j D) : M.mem g P := by
  obtain ⟨r,mr,ev⟩ := injection_lifts ok m s.loc.nat n inj
  have rp := s.lists _ mr
  obtain ⟨B,bp,rb,t⟩ := s.bounds _ rp
  have range i (iw : M.mem i M.omega) := (ordered_parts t (t _ rb _ (mr.2 _ iw).2)).2
  have v : M.Map r M.omega B := ⟨mr.1,fun i iw => ⟨range _ iw,(mr.2 _ iw).2⟩⟩
  obtain ⟨b,bp,bm,e⟩ := s.loc.compose dp s.loc.nat bp jp rp n v
  have m' : M.Map g D B := by
    refine ⟨m.1,?_⟩
    intro i id
    refine ⟨?_,(m.2 _ id).2⟩
    rw [←ev _ id]
    exact range _ (n.2 _ id).1
  rwa [M.map_ext m' bm (fun _ x => (ev _ x).symm.trans (e _ x).symm)]

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


