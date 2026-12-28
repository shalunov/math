import RelaySeparateStreams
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

theorem separate_pair (d : Grid V π) (u : ContinuousBits V f) (v : ContinuousBits V g)
    (s : SigmaC V S) (a : V.sub U (C V)) (b : V.sub X (C V))
    (p : ∀ t, V.mem t U → ¬relationWF V V.omega π (V.app f t))
    (q : ∀ t, V.mem t X → ¬relationWF V V.omega π (V.app g t))
    (e : ∀ t, V.mem t (C V) → relationWF V V.omega π (V.app f t) ∨
      relationWF V V.omega π (V.app g t)) :
    ∃ B, V.mem B S ∧ V.sub U B ∧ ∀ x, V.mem x X → ¬V.mem x B := by
  by_contra h
  change tangled V S U X at h
  obtain ⟨i,Y,j,y,w⟩ := h.start s a u.1 p
  have m : V.sub Y (C V) := fun _ k => a _ (j _ k)
  obtain ⟨k,Z,r,z,o⟩ := (y.swap s m).start s b v.1 q
  have n : V.sub Z (C V) := fun _ l => b _ (r _ l)
  obtain ⟨A,l⟩ := V.cartesian V.omega (V.power (C V))
  have c : linked V V.omega π S f g (V.ordered i Y) (V.ordered k Z) :=
    ⟨_,_,_,_,rfl,rfl,w,o,z.swap s n⟩
  obtain ⟨t,t₀,t₁,t₂⟩ := c.conflict s l
    ((product_entry l _ _).mpr ⟨w.1,(V.laws.power_spec _ _).mpr m⟩)
    ((product_entry l _ _).mpr ⟨o.1,(V.laws.power_spec _ _).mpr n⟩) d u v
  exact t₂ ((e _ t₀).resolve_left t₁)

theorem fall_set (u : V.Map f (C V) (C V)) (π : V.obj) :
    ∃ U, ∀ t, V.mem t U ↔ V.mem t (C V) ∧ ¬relationWF V V.omega π (V.app f t) := by
  obtain ⟨U,r⟩ := V.cut (C V) (push V.omega (push π (V.env f)))
    (fun z => ∃ y, V.atPair (z 3) (z 0) y ∧ ¬relationWF V (z 1) (z 2) y)
    (by unfold relationWF Bit Address; int16410)
  change ∀ t, V.mem t U ↔ V.mem t (C V) ∧ ∃ y, V.atPair f t y ∧ ¬relationWF V V.omega π y at r
  exact ⟨U,fun t => (r _).trans (and_congr_right fun k => ⟨fun ⟨_,p,q⟩ => by rwa [map_at u p],
    fun q => ⟨_,(u.2 _ k).2,q⟩⟩)⟩

theorem souslin_event {P : V.obj → Prop} (d : Grid V π) (u : ContinuousBits V f)
    (v : ContinuousBits V g)
    (p : ∀ t, V.mem t (C V) → (P t ↔ relationWF V V.omega π (V.app f t)))
    (q : ∀ t, V.mem t (C V) → (¬P t ↔ relationWF V V.omega π (V.app g t))) :
    Event V P := by
  obtain ⟨U,r⟩ := fall_set v.1 π
  obtain ⟨X,k⟩ := fall_set u.1 π
  have a : V.sub U (C V) := fun _ m => ((r _).mp m).1
  have b : V.sub X (C V) := fun _ m => ((k _).mp m).1
  have e (t) (m : V.mem t (C V)) : V.mem t U ↔ P t := by rw [r,and_iff_right m,←q _ m,not_not]
  refine ⟨U,⟨a,?_⟩,e⟩
  intro S s
  obtain ⟨B,y,j,z⟩ := separate_pair d v u s a b
    (fun _ h => ((r _).mp h).2) (fun _ h => ((k _).mp h).2)
    (fun t m => by rw [←p _ m,←q _ m]; tauto)
  have w : V.sub B (C V) := (V.laws.power_spec _ _).mp (s.1 _ y)
  have eq : U = B := by
    apply V.laws.ext
    intro t
    refine ⟨j _,fun h => (e _ (w _ h)).mpr ((p _ (w _ h)).mpr ?_)⟩
    exact Classical.byContradiction (fun l => z _ ((k _).mpr ⟨w _ h,l⟩) h)
  exact eq.symm ▸ y

end IU13B2.Dyadic.InternalTree.Loom
