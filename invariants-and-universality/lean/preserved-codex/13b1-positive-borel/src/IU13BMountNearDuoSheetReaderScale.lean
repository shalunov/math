import IU13BMountNearDuoSheetReaderScored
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

variable (sys : RunSystem p₀ I₀ E₀ Γ Catalog d (M.app V μ) u τ₀ w₀ D K left right)

variable {Aₛ Bₛ : Snapshot M}

variable (o : RecordedData p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀)

variable {l : M.obj} {Cₛ : Snapshot M}
variable (ok : DefaultEmpty M) (run : LoggedRun M Clock K D left right z U)

variable {π G₁ H₁ P₁ : M.obj}

variable (ex : Execution p₀ I₀ E₀ Γ Catalog Table d u R μ V τ₀ w₀ D K left right z r U p G)
variable (sel : Selected p₀ I₀ E₀ Γ Catalog d (M.app V μ) τ₀ w₀ U G n Aₛ Bₛ P F H g v ξ π)

variable (it : Iterated M Clock (M.app V μ) U G L O J T A F)

def Cost (p₀ : Policy e₁ Clock νH) (U i a : M.obj) :=
  (i = M.empty ∧ a = scoreRoot p₀) ∨
    (∃ n, M.mem n M.omega ∧ i = M.succ n ∧ ∃ A : Snapshot M, A.At U n ∧ a = scoreAt p₀ A)

theorem code_value (ok : DefaultEmpty M) (p₀ : Policy e₁ Clock νH) (U : M.obj) (n a : Nat) :
    CodeWith M (fun q => ∃ A : Snapshot M, A.At U (q n) ∧ q a = scoreAt p₀ A) := by
  have test : CodeWith M (fun q => ∃ b X f h i ms ls cs r l k t u w x s,
      M.app U (q n) = M.ordered b (probe M X f h i ms ls cs ⟨r,l,k,t,u,w,x,s⟩) ∧
      q a = M.app (M.app f p₀.score) (ready M h)) := by
    iterate 16 apply CodeWith.some
    apply CodeWith.both
    · simp only [probe,Loom.packet]
      playcode ok
    unfold ready
    playcode ok
  apply test.congr
  intro q
  constructor
  · rintro ⟨b,X,f,h,i,ms,ls,cs,r,l,k,t,u,w,x,s,e⟩
    exact ⟨⟨b,X,f,h,i,ms,ls,cs,⟨r,l,k,t,u,w,x,s⟩⟩,e⟩
  rintro ⟨⟨b,X,f,h,i,ms,ls,cs,⟨r,l,k,t,u,w,x,s⟩⟩,e⟩
  exact ⟨b,X,f,h,i,ms,ls,cs,r,l,k,t,u,w,x,s,e⟩

theorem code_cost (ok : DefaultEmpty M) (p₀ : Policy e₁ Clock νH) (U : M.obj) (i a : Nat) :
    CodeWith M (fun q => Cost p₀ U (q i) (q a)) := by
  unfold Cost
  apply CodeWith.either
  · playcode ok
  apply CodeWith.some
  iterate 2
    apply CodeWith.both
    · playcode ok
  exact code_value ok p₀ U 0 (a+1)

include ex in
theorem Execution.cost (iw : M.mem i M.omega) : ∃ x, Cost p₀ U i x := by
  rcases index_split ex.ok iw with e|⟨n,nw,e⟩
  · exact ⟨_,.inl ⟨e,rfl⟩⟩
  obtain ⟨A,a,_⟩ := (ex.system.valid ex.ok ex.run n nw).snapshot
  exact ⟨_,.inr ⟨n,nw,e,A,a,rfl⟩⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

