import ShuttleEntry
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

def ownDense : Formula :=
  both (subset 2 0) (.all (.imp (.mem 0 1) (ex (both (.mem 0 4) (entry 3 0 1)))))

theorem inside_dense (h : V.isTrans H) (r : Nat → V.obj)
    (p : V.mem (r 0) H) (l : V.mem (r 1) H) (b : V.mem (r 2) H) :
    Sat V H r ownDense ↔ DenseOn V (r 0) (r 1) (r 2) := by
  unfold ownDense
  rw [inside_both]
  constructor
  · rintro ⟨i,j⟩
    refine ⟨fun _ a => i _ (h _ b _ a) a,?_⟩
    intro x m
    have t := j x (h _ p _ m) m
    obtain ⟨y,k,q⟩ := (inside_ex _ _ _ _).mp t
    obtain ⟨d,e⟩ := (inside_both _ _ _ _ _).mp q
    exact ⟨y,d,(inside_entry h (push y (push x r)) 3 0 1 l k (h _ p _ m)).mp e⟩
  rintro ⟨i,j⟩
  refine ⟨fun _ _ a => i _ a,?_⟩
  intro x t m
  obtain ⟨y,a,d⟩ := j _ m
  exact (inside_ex _ _ _ _).mpr ⟨y,h _ b _ a,(inside_both _ _ _ _ _).mpr
    ⟨a,(inside_entry h (push y (push x r)) 3 0 1 l (h _ b _ a) t).mpr d⟩⟩

theorem dense_compare (c : Collapse V H A U f forms) (h : V.isTrans H)
    (a : ownDense ∈ forms) (p : V.mem P A) (l : V.mem L A) (b : V.mem B A) :
    DenseOn V (V.app f P) (V.app f L) (V.app f B) ↔ DenseOn V P L B := by
  let r := push P (push L (V.env B))
  have i : ∀ n, V.mem (r n) A := by
    rintro (_|_|n)
    · exact p
    · exact l
    exact b
  have u (n) := (c.maps.1.2 _ (i n)).1
  have v (n) := c.hull.inside _ (i n)
  exact (inside_dense c.transitive (fun n => V.app f (r n)) (u 0) (u 1) (u 2)).symm.trans
    ((c.elementary a r i).trans (inside_dense h r (v 0) (v 1) (v 2)))

end IU13B2.Dyadic.InternalTree.Loom
