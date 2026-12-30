import IU13BMountNearDuoSheetReaderCodeAdvance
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
def RealizedTurn (p₀ : Policy e₁ Clock νH) (I₀ E₀ Γ Catalog d Z τ₀ w₀ f h₀ i : M.obj)
    (r₁ : Loom.GStarRound M) (N g h v ξ models' labels' charts' b key : M.obj) :=
  ∃ flag want x y k, ∃ r₂ : Loom.GStarRound M,
    key = M.ordered x (probe M N h y k models' labels' charts' r₂) ∧
    Pick M Clock r₁.n flag want ∧ (flag = M.empty → want = b) ∧
    Ascending p₀ I₀ E₀ f h g h₀ r₁ v flag want x y r₂ i ξ k ∧
    Charted p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ N h y k models' labels' charts' r₂

theorem code_realized (ok : DefaultEmpty M) (p₀ : Policy e₁ Clock νH)
    (I₀ E₀ Γ Catalog d Z τ₀ w₀ : M.obj) (f h₀ i n l k t u w a s N g h v ξ models' labels' charts' b key : Nat) :
    CodeWith M (fun q => RealizedTurn p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ (q f) (q h₀) (q i) ⟨q n,q l,q k,q t,q u,q w,q a,q s⟩ (q N) (q g) (q h) (q v) (q ξ) (q models') (q labels') (q charts') (q b) (q key)) := by
  have test : CodeWith M (fun q => ∃ flag want x y m n' l' k' t' u' w' a' s',
      (q key) = M.ordered x (probe M (q N) (q h) y m (q models') (q labels') (q charts')
        ⟨n',l',k',t',u',w',a',s'⟩) ∧
      Pick M Clock (q n) flag want ∧ (flag = M.empty → want = q b) ∧
      Ascending p₀ I₀ E₀ (q f) (q h) (q g) (q h₀) ⟨q n,q l,q k,q t,q u,q w,q a,q s⟩ (q v) flag want x y ⟨n',l',k',t',u',w',a',s'⟩ (q i) (q ξ) m ∧
      Charted p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀ (q N) (q h) y m (q models') (q labels') (q charts')
        ⟨n',l',k',t',u',w',a',s'⟩) := by
    iterate 13 apply CodeWith.some
    apply CodeWith.both
    · simp only [probe,Loom.packet]
      playcode ok
    apply CodeWith.both
    · apply code_pick M Clock _ _ _ ok
    apply CodeWith.both
    · playcode ok
    apply CodeWith.both
    · apply code_ascending ok p₀ I₀ E₀
    apply code_charted ok p₀ I₀ E₀ Γ Catalog d Z τ₀ w₀
  apply test.congr
  intro q
  constructor
  · rintro ⟨fl,wa,x,y,m,n,l,k,t,u,w,a,s,h⟩
    exact ⟨fl,wa,x,y,m,⟨n,l,k,t,u,w,a,s⟩,h⟩
  rintro ⟨fl,wa,x,y,m,r,h⟩
  exact ⟨fl,wa,x,y,m,r.n,r.l,r.k,r.t,r.u,r.w,r.x,r.s,h⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

