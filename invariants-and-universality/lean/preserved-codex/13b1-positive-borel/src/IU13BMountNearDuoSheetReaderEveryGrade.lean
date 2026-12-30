import IU13BMountNearDuoSheetReaderJumpCut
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
def Wider (M : ZFCModel.{0}) (X δ b : M.obj) :=
  ∀ a, M.mem a b → Grade M X a δ b

theorem Wider.of_regular (cf : M.Cofinality b b) (wd : M.mem M.omega δ) (db : M.mem δ b) :
    Wider M X δ b := by
  have ord := grade_regular (P := X) cf wd db
  refine fun a ab => ⟨ord.1,db,ord.2.2.1,?_⟩
  intro g _ m
  by_contra no
  apply cf.2.2 _ ab
  refine ⟨g,m,?_⟩
  intro x xb
  by_contra bad
  apply no
  refine ⟨x,xb,?_⟩
  intro i ia y yb p
  rcases ord.1.2.2 x y xb yb with e|lt|lt
  · exact (bad ⟨i,ia,.inl (e.trans (map_at m p).symm)⟩).elim
  · exact (bad ⟨i,ia,.inr (by rw [map_at m p]; exact lt)⟩).elim
  exact lt

theorem ci_wider (d b : Nat) : Scope.codesIn (fun M P q => Wider M P (q d) (q b)) :=
  ciBall b (ci_grade 0 (d+1) (b+1))

def OnWider (M : ZFCModel.{0}) (X δ D r : M.obj) :=
  ∀ t, M.mem t D → ∀ b, M.mem b X → M.atPair r t b → Wider M X δ b

theorem ci_on_wider :
    Scope.codesIn (fun M P v => OnWider M P (v 0) (v 1) (v 2)) :=
  ciBall 1 (ciAll (ciImp (ciEntry 4 1 0) (ci_wider 2 0)))

theorem TallScores.wider (scores : TallScores M δ D r)
    (el : Elementary M X Y j) (tx : M.isTrans X) (ty : M.isTrans Y)
    (wd : M.mem M.omega δ) (dd : M.mem δ X) (dx : M.mem D X) (rx : M.mem r X)
    (m : M.Map r D α) (fix : M.app j δ = δ) :
    OnWider M Y δ (M.app j D) (M.app j r) := by
  have s : OnWider M X δ D r := by
    intro t td b _ tb
    rw [←map_at m tb]
    exact Wider.of_regular (scores _ td).1 wd (scores _ td).2
  let row : Nat → M.obj := push δ (push D (fun _ => r))
  have ok : ∀ n, M.mem (row n) X := push_read dd (push_read dx (fun _ => rx))
  have h : OnWider M Y (M.app j δ) (M.app j D) (M.app j r) :=
    (transport_local ci_on_wider el tx ty 2 row rx (fun n _ => ok n)).mp s
  rwa [fix] at h

end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman


