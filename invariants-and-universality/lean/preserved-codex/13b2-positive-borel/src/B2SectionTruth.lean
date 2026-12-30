import B2SectionCode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}

noncomputable def sectionLevels (V : ZFCModel.{0}) (T x y : V.obj) : V.obj :=
  Classical.choose (exactSection.make V T x y)

theorem sectionLevels.read (V : ZFCModel.{0}) (T x y : V.obj) :
    exactSection V T x y (sectionLevels V T x y) :=
  Classical.choose_spec (exactSection.make V T x y)

theorem exactSection.equal (a : exactSection V T x y L) (b : exactSection V T x y P) :
    L = P := by
  have q : ∀ n, V.mem n V.omega → V.app L n = V.app P n :=
    fun n m => V.laws.ext _ _ (fun w => (a.2 n m w).trans (b.2 n m w).symm)
  apply V.laws.ext
  intro z
  constructor
  · intro h
    obtain ⟨n,w,rfl⟩ := a.1.1 _ h
    rw [q _ w]
    exact (b.1.2 _ w).2
  intro h
  obtain ⟨n,w,rfl⟩ := b.1.1 _ h
  rw [← q _ w]
  exact (a.1.2 _ w).2

def ordinalProjection (V : ZFCModel.{0}) (γ T x y : V.obj) :=
  ∃ f, V.Map f V.omega γ ∧ ∀ n, V.mem n V.omega → ∃ w, V.Map w n γ ∧
    V.sub w f ∧ sectionEntry V T x y n w

theorem exactSection.passes (a : exactSection V T x y L) :
    treePass V γ L ↔ ordinalProjection V γ T x y := by
  constructor
  · rintro ⟨f,m,h⟩
    refine ⟨f,m,?_⟩
    intro n k
    obtain ⟨w,⟨_,j,t⟩,u⟩ := h _ k
    exact ⟨w,t,u,(a.2 _ k _).mp j⟩
  rintro ⟨f,m,h⟩
  refine ⟨f,m,?_⟩
  intro n k
  obtain ⟨w,t,u,b⟩ := h _ k
  exact ⟨w,⟨k,(a.2 _ k _).mpr b,t⟩,u⟩

theorem sectionLevels.passes :
    treePass V γ (sectionLevels V T x y) ↔ ordinalProjection V γ T x y :=
  (sectionLevels.read V T x y).passes


end IU13B2.Dyadic.InternalTree.Loom
