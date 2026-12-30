import B2OverlapAbsolute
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
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}

structure signedTrees (V : ZFCModel.{0}) (R γ T U : V.obj) : Prop where
  height : V.Ordinal γ
  positive : ∀ x y, V.mem x (C V) → V.mem y (C V) →
    (ordinalProjection V γ T x y ↔ V.atPair R x y)
  negative : ∀ x y, V.mem x (C V) → V.mem y (C V) →
    (ordinalProjection V γ U x y ↔ ¬V.atPair R x y)

def freshGap (ι : Inclusion V N₀) (γ T U : V.obj) (x y : N₀.obj) :=
  N₀.mem x (C N₀) ∧ N₀.mem y (C N₀) ∧
    (¬∃ i j, V.mem i (C V) ∧ V.mem j (C V) ∧ ι.j i = x ∧ ι.j j = y) ∧
    ¬ordinalProjection N₀ (ι.j γ) (ι.j T) x y ∧ ¬ordinalProjection N₀ (ι.j γ) (ι.j U) x y

theorem signedTrees.gap (s : signedTrees V R γ T U) (ι : Inclusion V N₀)
    {x y : N₀.obj} (a : N₀.mem x (C N₀)) (b : N₀.mem y (C N₀))
    (t : ¬ordinalProjection N₀ (ι.j γ) (ι.j T) x y)
    (u : ¬ordinalProjection N₀ (ι.j γ) (ι.j U) x y) : freshGap ι γ T U x y := by
  refine ⟨a,b,?_,t,u⟩
  rintro ⟨i,j,m,n,rfl,rfl⟩
  by_cases q : V.atPair R i j
  · exact t (ordinalProjection.up ι ((s.positive _ _ m n).mpr q))
  exact u (ordinalProjection.up ι ((s.negative _ _ m n).mpr q))

theorem signedTrees.exact_iff (s : signedTrees V R γ T U) (ι : Inclusion V N₀) :
    exactProjections V N₀ R γ T U (ι.j γ) (ι.j T) (ι.j U) ↔
      ¬∃ x y, freshGap ι γ T U x y := by
  constructor
  · rintro h ⟨x,y,a,b,_,t,u⟩
    exact (h.covers _ _ a b).elim t u
  intro g
  refine ⟨s.positive,s.negative,?_,?_⟩
  · intro x y a b
    by_cases p : ordinalProjection N₀ (ι.j γ) (ι.j T) x y
    · exact .inl p
    exact .inr (Classical.byContradiction fun q => g ⟨x,y,s.gap ι a b p q⟩)
  intro x y _ _
  exact projection_disjoint ι (fun _ _ m n t u =>
    (s.negative _ _ m n).mp u ((s.positive _ _ m n).mp t))

end IU13B2.Dyadic.InternalTree.Loom
