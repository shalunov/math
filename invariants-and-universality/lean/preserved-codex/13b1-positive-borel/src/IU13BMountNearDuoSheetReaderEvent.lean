import IU13BMountNearDuoSheetReaderSnapshot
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

variable (sys : RunSystem p₀ I₀ E₀ Γ Catalog d Z u τ₀ w₀ D K left right)

variable {Aₛ Bₛ : Snapshot M}

def Event (U n : M.obj) (Q : Snapshot M → Prop) :=
  ∃ A : Snapshot M, A.At U n ∧ Q A

theorem code_event (U : M.obj) (n : Nat) (Q : Snapshot M → Prop)
    (code : CodeWith M (fun v => ∃ b X f h i m l c r j k t u w x s,
      M.app U (v n) = M.ordered b (probe M X f h i m l c ⟨r,j,k,t,u,w,x,s⟩) ∧
      Q ⟨b,X,f,h,i,m,l,c,⟨r,j,k,t,u,w,x,s⟩⟩)) :
    CodeWith M (fun v => Event U (v n) Q) := by
  apply code.congr
  intro v
  constructor
  · rintro ⟨b,X,f,h,i,m,l,c,r,j,k,t,u,w,x,s,eq,hq⟩
    exact ⟨⟨b,X,f,h,i,m,l,c,⟨r,j,k,t,u,w,x,s⟩⟩,eq,hq⟩
  rintro ⟨⟨b,X,f,h,i,m,l,c,⟨r,j,k,t,u,w,x,s⟩⟩,eq,hq⟩
  exact ⟨b,X,f,h,i,m,l,c,r,j,k,t,u,w,x,s,eq,hq⟩

theorem Event.get {Q : Snapshot M → Prop} (ev : Event U n Q) (atA : Aₛ.At U n) : Q Aₛ := by
  obtain ⟨_,atB,q⟩ := ev
  exact Snapshot.same atB atA ▸ q

theorem propagate (_ok : DefaultEmpty M) (Q : Snapshot M → Prop)
    (code : CodeWith M (fun s => Event U (s 0) Q)) (first : Event U j Q)
    (step : ∀ n, M.mem n M.omega → M.mem j (M.succ n) → Event U n Q → Event U (M.succ n) Q) :
    ∀ n, M.mem n M.omega → M.mem j (M.succ n) → Event U n Q := by
  have test : CodeWith M (fun s => M.mem j (M.succ (s 0)) → Event U (s 0) Q) := by
    apply CodeWith.imp _ code
    playcode _ok
  refine test.induct (M.env M.empty) ?_ ?_
  · intro e
    have eq : j = M.empty := ((M.mem_succ _ _).mp e).resolve_left (M.laws.empty_spec _)
    exact eq ▸ first
  intro n nw ih e
  rcases (M.mem_succ (M.succ n) j).mp e with le | eq
  · exact step n nw le (ih le)
  exact eq ▸ first
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
