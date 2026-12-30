import IU13BMountNearDuoSheetReaderAtlas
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

variable {A₀ F₀ R₀ : M.obj}

variable {Q Λ Ψ Δ ι Ξ : M.obj}
variable (atlas : Atlas M δ W d (M.app V μ) L A C)
variable (full : FullOrder M L O J T A F)

def Narrow (M : ZFCModel.{0}) (A Λ i j f : M.obj) :=
  ∃ g, StageArrow M A i j g ∧ M.Map f (M.app Λ i) (M.app Λ j) ∧
    ∀ x, M.mem x (M.app Λ i) → M.app f x = M.app g x

include full in
theorem Narrow.unique (b : Narrow M A Λ i j f) (a : Narrow M A Λ i j h) : f = h := by
  obtain ⟨g,s,m,e⟩ := b
  obtain ⟨l,r,n,d⟩ := a
  obtain rfl := full.tree.unique _ _ _ _ s r
  exact M.map_ext m n (fun x xx => (e x xx).trans (d x xx).symm)

include full in
theorem Narrow.arrange (ok : DefaultEmpty M) (bank : M.Map Λ M.omega Y) :
    ∃ Ψ Δ, (∀ i j f, StageArrow M Ψ i j f ↔ Narrow M A Λ i j f) ∧
      ∀ i j f, StageArrow M Ψ i j f → M.mem f Δ := by
  obtain ⟨B,pair⟩ := M.cartesian (M.sUnion Y) (M.sUnion Y)
  have loc i (iw : M.mem i M.omega) : M.sub (M.app Λ i) (M.sUnion Y) :=
    fun _ xx => (M.laws.union_spec _ _).mpr ⟨_,(bank.2 _ iw).1,xx⟩
  have bound i j f (a : Narrow M A Λ i j f) : M.mem f (M.power B) := by
    obtain ⟨g,h,m,_⟩ := a
    have line := (full.index _ _ _).mp h
    apply (M.laws.power_spec _ _).mpr
    intro t tf
    obtain ⟨x,xx,rfl⟩ := m.1 _ tf
    exact (pair _).mpr ⟨_,_,loc i line.1 _ xx,loc j line.target _ (m.2 _ xx).1,rfl⟩
  obtain ⟨D,b⟩ := M.cartesian M.omega M.omega
  let R := fun x h => ∃ i j, x = M.ordered i j ∧ Narrow M A Λ i j h
  have code : CodeWith M (fun q => R (q 1) (q 0)) := by
    unfold R Narrow StageArrow
    playcode ok
  obtain ⟨Ψ,rel⟩ := CodeWith.rel (Q := R) code D (M.power B)
  have exacts i j f : StageArrow M Ψ i j f ↔ Narrow M A Λ i j f := by
    constructor
    · rintro ⟨_,rfl,h⟩
      obtain ⟨_,_,a,b,e,l⟩ := relation_extent rel h
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
      exact l
    rintro a
    obtain ⟨g,h,_⟩ := id a
    have line := (full.index _ _ _).mp h
    have dd := (b (M.ordered i j)).mpr ⟨_,_,line.1,line.target,rfl⟩
    exact ⟨_,rfl,(rel.2 _ _ dd (bound i j f a)).mpr ⟨_,_,rfl,a⟩⟩
  exact ⟨Ψ,_,exacts,fun i j f h => bound _ _ _ ((exacts i j f).mp h)⟩
end Reader
end Sheet
end Duo
end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman

