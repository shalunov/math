import IU13BMountNearDuoSheetReaderSelect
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
open IU16410.ZFCModel.Bank13B2 RankSets

structure ImageTurn (p₀ : Policy e₁ Clock νH) (I₀ E₀ f h : M.obj)
    (r : Loom.GStarRound M) : Prop where
  hist : M.mem h (M.app f p₀.book.H)
  active : M.mem (ready M h) (M.app f I₀)
  date : r.n = M.app (M.app f p₀.book.Length) h
  pointer : M.mem r.l M.omega
  move : M.app (M.app f p₀.first) (ready M h) = NodeCode.offered M h r
  issued : M.mem (NodeCode.offered M h r) (M.app f I₀)
  decrease : M.mem (M.app (M.app f p₀.score) (NodeCode.offered M h r))
    (M.app (M.app f p₀.score) (ready M h))
  legal : Loom.GStarII (shiftedAtoms e₁ f) r M.two (M.app (M.app f p₀.book.Prev) h)
    (M.app (M.app f p₀.book.Lens) h) (M.app (M.app f p₀.book.Words) h)
    (M.app (M.app f p₀.book.Subtypes) h) (M.app (M.app f p₀.book.Inputs) h)
  accepted : M.mem r.u (M.app f E₀)

theorem next_turn (el : Elementary M X P f) (tx : M.isTrans X) (tp : M.isTrans P)
    (o : Data p₀ I₀ E₀ X) (pref : Preferred p₀ I₀ E₀)
    (hist : M.mem h (M.app f p₀.book.H)) (active : M.mem (ready M h) (M.app f I₀)) :
    ∃ r : Loom.GStarRound M, ImageTurn p₀ I₀ E₀ f h r := by
  have up := lift_script el tx tp o.d0 o.d1 o.d2 o.d3 o.d4 o.d5 o.d6 o.d7 o.d8 o.d9 o.d10 o.d11 o.d12 o.d13 o.d14 o.d15 o.d16 o.d17 o.d18 o.d19 o.d20 o.d21 o.d22
    (script_at tx o pref)
  obtain ⟨ωfix,nfix⟩ := actual_selected_omega_fixed el tx tp o.d2
  have ew := M.laws.infinity.1.1
  have ow := M.laws.infinity.1.2 _ ew
  have tw := M.laws.infinity.1.2 _ ow
  rw [ωfix,nfix _ ew,nfix M.one ow,nfix M.two tw] at up
  obtain ⟨n,_,l,_,k,_,u,ue,t,_,s,_,V,_,L,_,W',_,T,_,D,_,m,mid,
    p,_,q,_,r₀,_,i,_,j,_,rfl,rfl,rfl,rfl,sel,na,nb,drop,date,prev,lens,words,subs,inputs,rule⟩ :=
    up _ hist _ active rfl
  let r : Loom.GStarRound M := ⟨n,l,k,t,u,M.empty,M.empty,s⟩
  have bit : (shiftedAtoms e₁ f).X = M.two := by
    change M.app f e₁.atoms.X = _
    rw [e₁.bx,nfix M.two tw]
  obtain ⟨lw,legal⟩ := Rule.target (r₁ := r) (pay := M.app f e₁.payload) (marks := M.app f a₁.marks)
    (fun _ _ _ => Iff.rfl) bit rule
  rw [←prev.read,←lens.read,←words.read,←subs.read,←inputs.read] at legal
  refine ⟨r,hist,active,date.read.symm,lw,sel.read,mid,?_,legal,ue⟩
  change M.mem (M.app (M.app f p₀.score) (M.ordered M.one (M.ordered h (M.ordered l (M.ordered t u)))))
    (M.app (M.app f p₀.score) (ready M h))
  rwa [na.read,nb.read]
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
