import RelayShelf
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

theorem height_nat (i : V.mem x V.omega) (n : Nat) : V.mem x (omegaTower V n) := by
  induction n generalizing x with
  | zero => exact i
  | succ n ih =>
    exact (V.laws.power_spec _ _).mpr (fun _ j => ih (small i _ j))

theorem height_ordered {n : Nat} (i : V.mem x (omegaTower V n)) (j : V.mem y (omegaTower V n)) :
    V.mem (V.ordered x y) (omegaTower V (n+2)) :=
  pair_power (pair_power i i) (pair_power i j)

theorem height_stems (W : Stock V) : V.sub W.stems (omegaTower V 8) := by
  intro x m
  apply (V.laws.power_spec _ _).mpr
  intro z i
  obtain ⟨_,_,_,_,j,k,a,b,rfl⟩ := (W.table _).mp (((W.stemsets _).mp m).1 _ i)
  exact height_ordered (height_nat j 5)
    (height_ordered (height_nat k 3) (height_ordered (n := 1) a b))

theorem height_down (h : V.isTrans H) {n m : Nat} (a : V.mem (omegaTower V n) H)
    (p : m ≤ n) : V.mem (omegaTower V m) H := by
  induction p with
  | refl => exact a
  | step _ ih => exact ih (down_tower h a)

theorem ambient_finite (h : SetAlgebra V H) (p : allSubsets V H)
    (o : V.mem V.omega H) (m : V.mem x H) :
    insideFinite V H V.omega x ↔ FiniteSet V x := by
  constructor
  · rintro ⟨_,n,f,_,j⟩
    exact finite_of_le ⟨f,j⟩ n
  rintro ⟨_,i,_,g,k,_⟩
  obtain ⟨_,a,b⟩ := h.product m (h.trans _ o _ i)
  refine ⟨_,i,_,p _ a _ ?_,g,k⟩
  intro t j
  obtain ⟨_,l,rfl⟩ := g.1 _ j
  exact (b _).mpr ⟨_,_,l,(g.2 _ l).1,rfl⟩

theorem shelves_ambient (h : SetAlgebra V H) (p : allSubsets V H)
    (t : V.mem (omegaTower V 8) H) : shelves V H V.omega V.empty := by
  have o : V.mem V.omega H := height_down h.trans (m := 0) t (by decide)
  have c : V.mem (C V) H := height_down h.trans (m := 1) t (by decide)
  intro X m x
  have w : Portion V H (C V) X := fun i =>
    ⟨fun j => ⟨h.trans _ m _ j,(V.laws.power_spec _ _).mpr ((x _ (h.trans _ m _ j)).mp j)⟩,
    fun ⟨a,b⟩ => (x _ a).mpr ((V.laws.power_spec _ _).mp b)⟩
  have eq : X = C V := V.laws.ext _ _ fun i =>
    (w i).trans ⟨And.right,fun j => ⟨h.trans _ c _ j,j⟩⟩
  subst X
  obtain ⟨W⟩ := stock_exists V
  obtain ⟨S,v⟩ := valid_stems_exist W
  constructor
  · refine ⟨S,p _ t _ (fun _ i => height_stems W _ ((v _).mp i).1),?_⟩
    intro s u
    exact (v _).trans (and_congr ((W.stemsets _).trans
      (and_congr (same_tags W h.trans w u).symm (ambient_finite h p o u).symm)) Iff.rfl)
  refine ⟨W.hands,p _ (height_down h.trans (m := 2) t (by decide)) _
    (fun _ i => (V.laws.power_spec _ _).mpr (((W.handsets _).mp i).1)),?_⟩
  intro s u
  exact (W.handsets _).trans (and_congr Iff.rfl (ambient_finite h p o u).symm)

end IU13B2.Dyadic.InternalTree.Loom
