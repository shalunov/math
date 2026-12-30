import IU13BMountNearDuoSheetReaderPerform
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

theorem Perform.select (now : ImageTurn p₀ I₀ E₀ f h₀ r₁)
    (bit : (shiftedAtoms e₁ f).X = M.two)
    (date : M.atPair (M.app f p₀.book.Length) h₀ r₁.n)
    (law : Perform M P M.empty M.one M.omega M.two (M.app f e₁.atoms.types) (M.app f e₁.atoms.arity)
      (M.app f p₀.filter) (M.app f e₁.atoms.high) (M.app f e₁.atoms.cap) r₁.n
      (M.app f p₀.book.Tape) (M.app f p₀.book.Inputs) (M.succ r₁.n)
      (M.app f p₀.raw) (M.app f p₀.edges) (M.app f p₀.reach) (M.app f p₀.score)
      (M.app f p₀.first) (M.app f p₀.book.H) (M.app f p₀.book.Length) flag want (M.app f I₀)) :
    React M P M.empty M.two (M.app f e₁.atoms.types) (M.app f e₁.atoms.arity)
      (M.app f p₀.filter) (M.app f e₁.atoms.high) (M.app f e₁.atoms.cap)
      (M.succ r₁.k) (M.succ (M.succ r₁.k)) r₁.n r₁.l r₁.k r₁.t r₁.u r₁.s h₀
      (M.app f p₀.book.Tape) (M.app f p₀.book.Inputs) (M.succ r₁.n)
      (M.app f p₀.raw) (M.app f p₀.edges) (M.app f p₀.reach) (M.app f p₀.score)
      (M.app f p₀.first) (M.app f p₀.book.H) (M.app f p₀.book.Length) flag want (M.app f I₀) := by
  obtain ⟨l,_,k,_,t,_,u,_,s,_,xs,_,m,_,p,_,b,_,c,_,q,_,r,_,rfl,rfl,rfl,rfl,
    given,inputs,tm,sm,front,rfl,rfl,ans⟩ := law _ now.hist _ now.active rfl date
  have eq := given.read.symm.trans now.move
  have pair := (ordered_inj (M := M) (ordered_inj (M := M) eq).2).2
  obtain ⟨le,tu⟩ := ordered_inj (M := M) pair
  obtain ⟨te,ue⟩ := ordered_inj (M := M) tu
  subst l t u
  obtain ⟨_,_,word,_,_,_,xm,stem,fit,_⟩ := now.legal
  rw [bit] at xm stem
  have ke : k = r₁.k := M.laws.ext _ _ fun i =>
    ⟨fun ik => (pair_domain word (tm.2 _ ik).2).1,fun ik => (pair_domain tm (word.2 _ ik).2).1⟩
  subst k
  have se : s = r₁.s := by
    apply M.map_ext sm stem
    intro i ik
    obtain ⟨j,_,sj,xj⟩ := front _ ik
    rw [←inputs.read] at xj
    exact (map_at sm sj).trans ((map_at xm xj).symm.trans (fit _ ik).2.symm)
  subst s
  exact ans

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
