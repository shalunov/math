import IU13BMountNearDuoSheetReaderStockReflect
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
def InsideTest (M : ZFCModel.{0}) (P f g S : M.obj) :=
  ∀ z, M.mem z P → (M.mem z S ↔
    ∃ i, M.mem i P ∧ ∃ k, M.mem k P ∧ ∃ u, M.mem u P ∧ ∃ v, M.mem v P ∧
    M.atPair f i u ∧ M.atPair g k v ∧ z = M.ordered i k ∧ M.mem u v)

theorem ci_test_inside (f g s : Nat) :
    Scope.codesIn (fun M P r => InsideTest M P (r f) (r g) (r s)) :=
  ciAll (ciIff (ciMem 0 (s+1)) (ciSome (ciSome (ciSome (ciSome (ciAnd (ciEntry (f+5) 3 1)
    (ciAnd (ciEntry (g+5) 2 0) (ciAnd (ciOrdered 4 3 2) (ciMem 1 0)))))))))

theorem inside_test_iff (loc : Local M P) (fp : M.mem f P) (gp : M.mem g P) (sp : M.mem S P) :
    InsideTest M P f g S ↔ ShortBinaryTest M f g S false := by
  have tr := loc.trans
  constructor
  · intro h z
    constructor
    · intro zs
      obtain ⟨i,_,k,_,u,_,v,_,a,b,c,m⟩ := (h z (tr _ sp _ zs)).mp zs
      exact ⟨i,k,u,v,a,b,c,m⟩
    rintro ⟨i,k,u,v,a,b,rfl,m⟩
    have ip := arg_left tr fp a
    have kp := arg_left tr gp b
    exact (h _ (loc.ordered ip kp)).mpr ⟨i,ip,k,kp,u,edge_mem tr fp a,v,edge_mem tr gp b,a,b,rfl,m⟩
  intro h z _
  rw [h]
  constructor
  · rintro ⟨i,k,u,v,a,b,e,m⟩
    exact ⟨i,arg_left tr fp a,k,arg_left tr gp b,u,edge_mem tr fp a,v,edge_mem tr gp b,a,b,e,m⟩
  rintro ⟨i,_,k,_,u,_,v,_,a,b,e,m⟩
  exact ⟨i,k,u,v,a,b,e,m⟩

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


