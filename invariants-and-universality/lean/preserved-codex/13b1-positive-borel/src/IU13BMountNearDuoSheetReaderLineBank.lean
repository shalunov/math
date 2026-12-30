import IU13BMountNearDuoSheetReaderLineJoin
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

theorem relation_extent {Q : M.obj → M.obj → Prop} (rel : M.Rel A B R Q)
    (e : M.atPair R x y) : M.mem x A ∧ M.mem y B ∧ Q x y := by
  obtain ⟨u,v,ua,vb,eq⟩ := rel.1 _ e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
  exact ⟨ua,vb,(rel.2 _ _ ua vb).mp e⟩

variable (tree : Grove M L O J)
include tree

theorem Grove.measure :
    ∃ D F, (∀ i, M.mem i M.omega → M.sub (M.app L i) D) ∧
      ∀ i j f, Line M L O J i j f → M.mem f F := by
  obtain ⟨A,ma⟩ := tree.bank
  have bd (i) (iw : M.mem i M.omega) : M.sub (M.app L i) (M.sUnion A) :=
    fun _ ax => (M.laws.union_spec _ _).mpr ⟨_,(ma.2 _ iw).1,ax⟩
  obtain ⟨C,pair⟩ := M.cartesian (M.sUnion A) (M.sUnion A)
  refine ⟨_,M.power C,bd,?_⟩
  intro i j f line
  apply (M.laws.power_spec _ _).mpr
  intro a af
  obtain ⟨x,xx,rfl⟩ := line.map.1 _ af
  exact (pair _).mpr ⟨_,_,bd _ line.1 _ xx,bd _ line.target _ (line.map.2 _ xx).1,rfl⟩

theorem Grove.order :
    ∃ T, ∀ i j, M.atPair T i j ↔ M.mem i j ∧ ∃ f, Line M L O J i j f := by
  have code : CodeWith M (fun q => M.mem (q 1) (q 0) ∧ ∃ f, Line M L O J (q 1) (q 0) f) := by
    apply CodeWith.both ((param_var M 1).mem (param_var M 0))
    apply CodeWith.some
    exact code_line tree.ok L O J 2 1 0
  obtain ⟨T,rel⟩ := CodeWith.rel (Q := fun i j => M.mem i j ∧ ∃ f, Line M L O J i j f)
    code M.omega M.omega
  refine ⟨T,fun _ _ => ⟨fun h => (relation_extent rel h).2.2,?_⟩⟩
  rintro ⟨ij,f,l⟩
  exact (rel.2 _ _ l.1 l.target).mpr ⟨ij,f,l⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

