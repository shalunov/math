import RelayPower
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

theorem tower_pool (V : ZFCModel.{0}) (P : V.obj) (n : Nat) : ∃ B, towerPool V P B n := by
  induction n with
  | zero => exact tower_zero V P
  | succ n ih =>
    obtain ⟨B,b⟩ := ih
    obtain ⟨R,r⟩ := tower_next V P B
    refine ⟨R,?_⟩
    intro O M sub G g
    obtain ⟨_,i,t⟩ := b M sub g
    obtain ⟨_,j,u⟩ := r M sub g _ i
    exact ⟨_,j,u.trans (congrArg (extension M g).power t)⟩

theorem down_tower (h : V.isTrans H) {n : Nat} (m : V.mem (omegaTower V (n+1)) H) :
    V.mem (omegaTower V n) H :=
  h _ m _ ((V.laws.power_spec _ _).mpr (refl _))

theorem pair_power (i : V.mem x X) (j : V.mem y X) :
    V.mem (V.pair x y) (V.power X) := by
  apply (V.laws.power_spec _ _).mpr
  intro z m
  exact ((V.laws.pair_spec _ _ _).mp m).elim (fun a => a.symm ▸ i) (fun a => a.symm ▸ j)

theorem first_bound : V.sub (pres V).carrier (omegaTower V 4) := by
  intro p i
  apply (V.laws.power_spec _ _).mpr
  intro t j
  obtain ⟨x,y,m,n,rfl⟩ := (((pres V).valid p).mp i).1 t j
  exact pair_power (pair_power m m) (pair_power m n)

theorem bank_ambient (h : SetAlgebra V H) (sub : allSubsets V H)
    (t : V.mem (omegaTower V 4) H) : assignmentBank V H V.omega V.empty := by
  have c : V.mem (C V) H := down_tower h.trans (down_tower h.trans (down_tower h.trans t))
  have y := sub _ t _ first_bound
  refine ⟨_,c,_,y,fun _ _ => V.laws.power_spec _ _,?_⟩
  intro p i
  rw [inner_condition i]
  constructor
  · intro j
    obtain ⟨a,b,⟨A,⟨f,m,z⟩,d⟩,w⟩ := ((pres V).valid p).mp j
    have r : V.mem A H := by
      apply sub _ c
      intro x l
      obtain ⟨_,s⟩ := (d x).mp l
      obtain ⟨_,_,k,_,e⟩ := a _ s
      exact (ordered_inj (M := V) e).1.symm ▸ k
    obtain ⟨_,q,v⟩ := h.product r (down_tower h.trans (n := 0) c)
    have u : V.mem f H := by
      apply sub _ q
      intro t s
      obtain ⟨_,k,rfl⟩ := m.1 _ s
      exact (product_entry v _ _).mpr ⟨k,(m.2 _ k).1⟩
    exact ⟨i,a,b,⟨_,⟨r,_,u,m,z⟩,d⟩,w⟩
  rintro ⟨_,a,b,⟨A,n,d⟩,w⟩
  exact ((pres V).valid p).mpr ⟨a,b,⟨A,n.count,d⟩,w⟩

end IU13B2.Dyadic.InternalTree.Loom
