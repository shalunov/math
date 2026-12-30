import IU13BMountNearDuoSheetReaderRule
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
theorem rule_at (turn : Turn p₀ h₀ r₁)
    (tr : M.isTrans U) (py : M.mem e₁.payload U) (mk : M.mem a₁.marks U)
    (du : M.mem e₁.atoms.domain U) (ex : M.mem e₁.atoms.exceeds U)
    (wd : M.mem p₀.book.Words U) :
    Rule M U M.empty M.omega M.two e₁.atoms.types e₁.atoms.arity e₁.atoms.domain
      e₁.atoms.elastic e₁.atoms.root e₁.atoms.exceeds e₁.payload a₁.marks
      r₁.n r₁.l r₁.k r₁.t r₁.u r₁.s (M.app p₀.book.Prev h₀) (M.app p₀.book.Lens h₀)
      (M.app p₀.book.Words h₀) (M.app p₀.book.Subtypes h₀) (M.app p₀.book.Inputs h₀) := by
  obtain ⟨nw,kw,tm,ut,ar,elastic,xm,sm,front,auth,⟨d,dom,h⟩,alt⟩ := turn.legal
  rw [e₁.bx] at xm sm
  obtain ⟨c,mark,dc⟩ := (e₁.auth _ _ _).mp auth
  obtain ⟨mu,cu⟩ := cell tr mk mark
  have paid := val_at e₁.pm ut
  have sw := M.laws.infinity.1.2 _ kw
  refine ⟨nw,turn.pointer,kw,tm,ut,⟨_,sw,_,M.laws.infinity.1.2 _ sw,rfl,rfl,ar⟩,
    elastic,xm,sm,?_,⟨_,mu,c,cu,_,(cell tr py paid.1).2,rfl,mark,paid,dc⟩,
    ⟨d,(cell tr du dom).2,dom,?_⟩,?_⟩
  · intro i ik
    obtain ⟨ni,e⟩ := front _ ik
    exact ⟨ni,_,(sm.2 _ ik).1,(sm.2 _ ik).2,by rw [e]; exact (xm.2 _ ni).2⟩
  · rcases h with h|⟨nz,b,p,bd⟩
    · exact .inl h
    exact .inr ⟨nz,b,bd,p⟩
  rcases alt with h|⟨nz,ln,j,v,b,lj,lv,lb,⟨jw,succ,vm,sub⟩,exc⟩
  · exact .inl h
  have wu := (cell tr wd (p₀.scheme.mount.words.2 _ turn.hist).2).2
  refine .inr ⟨nz,ln,j,jw,v,(cell tr wu lv).2,b,(cell tr ex exc).2,lj,lv,lb,succ,vm,?_,exc⟩
  intro i ij
  have ik : M.mem i r₁.k := by rw [succ]; exact below_top ij
  exact ⟨_,(vm.2 _ ij).1,(vm.2 _ ij).2,by rw [sub _ ij]; exact (tm.2 _ ik).2⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
