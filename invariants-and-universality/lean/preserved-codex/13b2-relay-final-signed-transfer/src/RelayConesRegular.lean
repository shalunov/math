import RelayConesInner
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

open IU11121.Hull

structure HighEnough (V : ZFCModel.{0}) (H : V.obj) : Prop where
  algebra : SetAlgebra V H
  subsets : allSubsets V H
  images : holdsImages V H
  tower : V.mem (omegaTower V 8) H
  above : cutAbove V H

theorem high_enough (V : ZFCModel.{0}) (x : V.obj) :
    ∃ H, V.mem x H ∧ HighEnough V H := by
  obtain ⟨_,_,H,h,p,_⟩ := universe_above V (V.pair x (omegaTower V 8))
  refine ⟨H,h.transitive _ p _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl)),
    ⟨h.transitive,fun {_ _} => h.pair,fun {_} => small_union h,?_⟩,
    fun _ a _ b => h.subset a b,?_,h.transitive _ p _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl)),cut_above h⟩
  · intro a b i j
    obtain ⟨t,w⟩ := V.cartesian a b
    exact ⟨_,small_product h i j w,w⟩
  intro a f b i m k
  obtain ⟨r,d⟩ := V.cut b (push a (V.env f))
    (fun s => ∃ x, V.mem x (s 1) ∧ V.atPair (s 2) x (s 0)) (by int16410)
  change ∀ z, V.mem z r ↔ V.mem z b ∧ ∃ x, V.mem x a ∧ V.atPair f x z at d
  have w (x) (j : V.mem x a) := (d _).mpr ⟨(m.2 _ j).1,x,j,(m.2 _ j).2⟩
  have z : V.Onto f a r := by
    intro y p
    obtain ⟨_,x,j,e⟩ := (d _).mp p
    exact ⟨x,j,map_at m e⟩
  have u : V.Map f a r := ⟨m.1,fun x j => ⟨w x j,(m.2 _ j).2⟩⟩
  refine ⟨r,closed_small h ?_ (ZFCModel.trans (size_of_range u z) (small_mem h i)),w⟩
  intro y p
  obtain ⟨_,j,rfl⟩ := z _ p
  exact k _ j

theorem HighEnough.at (h : HighEnough V H) {n : Nat} (b : n ≤ 8) :
    V.mem (omegaTower V n) H := height_down h.algebra.trans h.tower b

theorem HighEnough.omega (h : HighEnough V H) : V.mem V.omega H :=
  h.at (n := 0) (by decide)

theorem HighEnough.reals (h : HighEnough V H) : V.mem (C V) H :=
  h.at (n := 1) (by decide)

theorem HighEnough.port (h : HighEnough V H)
    {J : (V : ZFCModel.{0}) → V.obj → V.obj → V.obj → Prop} (a : portableLaw J)
    (i : J V H V.omega V.empty) : Sat V H (basePoint V) (codeOf a) := by
  have w : ∀ n, V.mem (basePoint V n) H := by
    rintro (_|_)
    · exact h.omega
    exact h.algebra.trans _ h.omega _ V.laws.infinity.1.1
  exact (Classical.choose_spec a V H h.algebra.trans _ w).mpr i

end IU13B2.Dyadic.InternalTree.Loom
