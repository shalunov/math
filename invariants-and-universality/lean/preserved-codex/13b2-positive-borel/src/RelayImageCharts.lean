import RelayImageLimits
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

theorem row_continuous (d : Grid V π) (u : V.mem i V.omega) (p : BorelMap V f)
    (w : ∀ t, V.mem t (C V) → ∀ n, V.mem n (V.app f t) ↔ Bit V π t i n) :
    ContinuousBits V f := by
  refine ⟨p.1,?_⟩
  intro n m
  obtain ⟨k,l,z⟩ := d.total u m
  have j (t) (h : V.mem t (C V)) : V.mem n (V.app f t) ↔ V.mem k t := by
    rw [w t h]
    refine ⟨?_,fun r => ⟨_,r,z⟩⟩
    rintro ⟨y,r,e⟩
    have eq := (map_at d.choose_spec.2.1 (address_iff.mp z)).symm.trans
      (map_at d.choose_spec.2.1 (address_iff.mp e))
    rwa [eq]
  exact ⟨_,V.laws.infinity.1.2 _ l,fun x y a b e =>
    (j _ a).trans ((e _ (end_mem _ _)).trans (j _ b).symm)⟩

theorem projection_charts (d : Grid V π) :
    ∃ f g, splitChart V π f g ∧ ContinuousBits V f ∧ ContinuousBits V g := by
  obtain ⟨_,a,b⟩ := chart_row d V.laws.infinity.1.1
  have n : V.mem V.one V.omega := V.laws.infinity.1.2 _ V.laws.infinity.1.1
  obtain ⟨_,c,l⟩ := chart_row d n
  refine ⟨_,_,⟨a,c,?_⟩,row_continuous d V.laws.infinity.1.1 a b,row_continuous d n c l⟩
  intro x y t u v w h
  have same {x y} (a : V.mem x (C V)) (b : V.mem y (C V))
      (i : ∀ n, V.mem n V.omega → (V.mem n x ↔ V.mem n y)) : x = y :=
    V.laws.ext _ _ (fun n => ⟨fun m => (i _ ((V.laws.power_spec _ _).mp a _ m)).mp m,
      fun m => (i _ ((V.laws.power_spec _ _).mp b _ m)).mpr m⟩)
  exact ⟨same (a.1.2 _ w).1 u (fun n i => (b _ w n).trans (left_row d h i)),
    same (c.1.2 _ w).1 v (fun n i => (l _ w n).trans (right_row d h i))⟩

theorem projected_event {P : V.obj → Prop}
    (p : ContinuousBits V f) (b : ∀ x, V.mem x (C V) → ∃ t, V.mem t U ∧ V.app f t = x)
    (u : BorelC V U) (q : Event V (fun t => V.mem t U ∧ P (V.app f t)))
    (q' : Event V (fun t => V.mem t U ∧ ¬P (V.app f t)))
    (w : ∀ x, V.mem x Y ↔ V.mem x (C V) ∧ P x) : Event V P := by
  obtain ⟨B,k,z⟩ := q
  obtain ⟨D,l,t⟩ := q'
  have j (x) (a : V.mem x B) := ((z _ (k.1 _ a)).mp a).2
  have i (x) (a : V.mem x D) := ((t _ (l.1 _ a)).mp a).2
  refine ⟨Y,⟨fun _ h => ((w _).mp h).1,?_⟩,fun _ h => (w _).trans (and_iff_right h)⟩
  intro S s
  obtain ⟨A,m,r,v⟩ := image_separation s p k l
    (fun x y a c e => i _ c (e ▸ j _ a))
  have a₀ := (V.laws.power_spec _ _).mp (s.1 _ m)
  have e : A = Y := by
    apply V.laws.ext
    intro x
    rw [w]
    constructor
    · intro a
      obtain ⟨n,n₀,rfl⟩ := b _ (a₀ _ a)
      exact ⟨a₀ _ a,Classical.byContradiction (fun o => v _ ((t _ (u.1 _ n₀)).mpr ⟨n₀,o⟩) a)⟩
    rintro ⟨c,o⟩
    obtain ⟨n,n₀,rfl⟩ := b _ c
    exact r _ ((z _ (u.1 _ n₀)).mpr ⟨n₀,o⟩)
  exact e ▸ m

end IU13B2.Dyadic.InternalTree.Loom
