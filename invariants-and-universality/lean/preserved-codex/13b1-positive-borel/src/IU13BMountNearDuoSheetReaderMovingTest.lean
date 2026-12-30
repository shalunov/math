import IU13BMountNearDuoSheetReaderLocated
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

def ComposesAt (M : ZFCModel.{0}) (P c h b : M.obj) :=
  ∀ x, M.mem x P → ∀ y, M.mem y P → ∀ z, M.mem z P →
    M.atPair c x z → M.atPair h x y → M.atPair b y z

def EdgeLaw (M : ZFCModel.{0}) (P D E i k h : M.obj) :=
  ∀ c, M.mem c P → ∀ b, M.mem b P → ∀ t, M.mem t D → ∀ u, M.mem u D →
    t = M.ordered i c → u = M.ordered k b → ComposesAt M P c h b → M.atPair E t u

theorem ci_composes (c h b : Nat) :
    Scope.codesIn (fun M P q => ComposesAt M P (q c) (q h) (q b)) :=
  ciAll (ciAll (ciAll (ciImp (ciEntry (c+3) 2 0) (ciImp (ciEntry (h+3) 2 1)
    (ciEntry (b+3) 1 0)))))

theorem ci_edgeLaw :
    Scope.codesIn (fun M P q => EdgeLaw M P (q 0) (q 1) (q 2) (q 3) (q 4)) :=
  ciAll (ciAll (ciBall 2 (ciBall 3 (ciImp (ciOrdered 1 6 3)
    (ciImp (ciOrdered 0 7 2) (ciImp (ci_composes 3 8 2) (ciEntry 5 1 0)))))))

theorem EdgeLaw.from_move (tx : M.isTrans X) (hp : M.mem h X)
    (ij : M.atPair T i k) (edge : StageArrow M J i k h)
    (act : ∀ t u, M.mem t D → M.mem u D → CopyMove M T J t u → M.atPair E t u) :
    EdgeLaw M X D E i k h := by
  intro c cx b _ t td u ud e w comp
  apply act _ _ td ud
  refine ⟨i,c,k,b,h,e,w,ij,edge,?_⟩
  intro x y z a r
  have v := ordered_parts tx (tx _ cx _ a)
  exact comp _ v.1 _ (ordered_parts tx (tx _ hp _ r)).2 _ v.2 a r

theorem EdgeLaw.shift (el : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (dp : M.mem D X) (ep : M.mem E X) (ip : M.mem i X) (kp : M.mem k X) (hp : M.mem h X)
    (law : EdgeLaw M X D E i k h) :
    EdgeLaw M Y (M.app j D) (M.app j E) (M.app j i) (M.app j k) (M.app j h) := by
  let row : Nat → M.obj := push D (push E (push i (push k (fun _ => h))))
  have valid : ∀ n, M.mem (row n) X :=
    push_read dp (push_read ep (push_read ip (push_read kp (fun _ => hp))))
  exact (transport_local ci_edgeLaw el tx ty 4 row hp (fun k _ => valid k)).mp law

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


