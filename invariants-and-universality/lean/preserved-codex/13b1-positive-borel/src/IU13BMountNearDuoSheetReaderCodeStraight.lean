import IU13BMountNearDuoSheetReaderRoutes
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
variable {charts models' labels' charts' : M.obj}
variable {left right : M.obj}

set_option maxHeartbeats 1000000
theorem code_straight (ok : DefaultEmpty M) (Clock U G : M.obj) (i X m f : Nat) :
    CodeWith M (fun q => Straight M Clock U G (q i) (q X) (q m) (q f)) := by
  have test : CodeWith M (fun q => ∃ b A h y k ms ls cs n l j t u w x s,
      M.app U (q i) = M.ordered b (probe M A h y k ms ls cs ⟨n,l,j,t,u,w,x,s⟩) ∧
      q X = A ∧ q m = M.app Clock (q i) ∧
      ((q i = M.empty ∧ q f = h) ∨
        ∃ n π, M.mem n M.omega ∧ q i = M.succ n ∧ M.app G n = M.ordered (q f) π)) := by
    iterate 16 apply CodeWith.some
    apply CodeWith.both
    · simp only [probe,Loom.packet]
      playcode ok
    playcode ok
  apply test.congr
  intro q
  constructor
  · rintro ⟨b,A,h,y,k,ms,ls,cs,n,l,j,t,u,w,x,s,e⟩
    exact ⟨⟨b,A,h,y,k,ms,ls,cs,⟨n,l,j,t,u,w,x,s⟩⟩,e⟩
  rintro ⟨⟨b,A,h,y,k,ms,ls,cs,⟨n,l,j,t,u,w,x,s⟩⟩,e⟩
  exact ⟨b,A,h,y,k,ms,ls,cs,n,l,j,t,u,w,x,s,e⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

