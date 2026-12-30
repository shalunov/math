import IU13BMountNearDuoSheetReaderSound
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

def Closes (M : ZFCModel.{0}) (L O J k : M.obj) :=
  ∀ i j f g, Line M L O J i j f → Line M L O J j k g →
    ∃ h, Line M L O J i k h ∧ ∀ x, M.mem x (M.app L i) → M.app h x = M.app g (M.app f x)

theorem code_closes (ok : DefaultEmpty M) (L O J : M.obj) :
    CodeWith M (fun q => Closes M L O J (q 0)) := by
  unfold Closes
  iterate 4 apply CodeWith.every
  apply CodeWith.imp (code_line ok L O J 3 2 1)
  apply CodeWith.imp (code_line ok L O J 2 4 0)
  apply CodeWith.some
  apply CodeWith.both (code_line ok L O J 4 5 0)
  playcode ok

variable (tree : Grove M L O J)
include tree

theorem Grove.closes : ∀ k, M.mem k M.omega → Closes M L O J k := by
  refine strong_dates (P := Closes M L O J) (code_closes tree.ok L O J) ?_
  intro k kw ih i j f g a b
  rcases b.view with ⟨rfl,id⟩|⟨_,nz,g',prev,step⟩
  · exact ⟨f,a,fun _ x => (id.2 _ (a.map.2 _ x).1).symm⟩
  have lk := tree.parent k kw nz
  obtain ⟨h,line,eq⟩ := ih _ lk _ _ _ _ a prev
  have el := (tree.sound _ line.target _ _ line).1
  obtain ⟨c,comp,ev⟩ := actual_elementary_composition el (tree.edge _ kw)
  have ik : M.mem i k := by
    rcases tree.dates _ line.target _ _ line with l|e
    · exact M.omega_ord.2.1 _ kw _ lk _ l
    exact e.symm ▸ lk
  have ne : k ≠ i := fun e => not_self M _ (e ▸ ik)
  refine ⟨c,line.extend kw ne nz comp.1 ev,?_⟩
  intro x xi
  rw [ev _ xi,eq _ xi,step _ (a.map.2 _ xi).1]
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

