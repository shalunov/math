import RelayVoteSlots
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

theorem dark_slots (c : Collapse V H A U f forms)
    (e : Inclusion V E) (s : V.sub X A) (l : V.mem X A) (r : V.mem R A) (k : V.mem K A)
    {t₁ : E.obj} (t₀ : E.mem t₁ (C E))
    {F₁ B₁ : E.obj} (d : ∀ x, V.mem x X → (E.mem (e.j x) B₁ ↔ E.mem (collapsed e f x) F₁))
    (m : V.mem x X) :
    Dark E (e.j X) (e.j R) (e.j K) t₁ B₁ (e.j x) ↔
      Dark E (collapsed e f X) (collapsed e f R) (collapsed e f K) t₁ F₁ (collapsed e f x) := by
  unfold Dark
  apply and_congr <;> apply not_congr
  · refine exists_congr fun y => and_congr_right fun j => ?_
    have y₀ := (E.laws.power_spec _ _).mp t₀ _ j
    rw [←e.natural] at y₀
    obtain ⟨n,n₀,rfl⟩ := (e.members _ _).mp y₀
    have v := entry_collapsed c e (s _ m) (c.hull.digits _ n₀) k
    have a : collapsed e f n = e.j n := by rw [collapsed,c.digit n₀]
    rw [a] at v
    exact (entry_lift e _ _ _).trans v.symm
  constructor
  · rintro ⟨y,v,p,q⟩
    obtain ⟨y,y₀,rfl⟩ := (e.members _ _).mp v
    exact ⟨_,(slot_image c e l s _).mpr ⟨_,y₀,rfl⟩,
      (entry_collapsed c e (s _ m) (s _ y₀) r).mpr ((entry_lift e _ _ _).mp p),(d _ y₀).mp q⟩
  rintro ⟨y,v,p,q⟩
  obtain ⟨y,y₀,rfl⟩ := (slot_image c e l s _).mp v
  exact ⟨_,(e.mem _ _).mpr y₀,
    (entry_lift e _ _ _).mpr ((entry_collapsed c e (s _ m) (s _ y₀) r).mp p),(d _ y₀).mpr q⟩

theorem pull_vote (c : Collapse V H A U f forms)
    (e : Inclusion V E) (s : V.sub X A) (l : V.mem X A) (r : V.mem R A) (k : V.mem K A)
    {t₁ : E.obj} (t₀ : E.mem t₁ (C E))
    (a : Circuit V X R B g) (i₀ : V.mem i X)
    (v : castsVote E G₀ (collapsed e f X) (collapsed e f R) (collapsed e f K) t₁
      (collapsed e f i) β) :
    Lit E (e.j X) (e.j R) (e.j K) t₁ (e.j i) ↔ β := by
  obtain ⟨F,_,p,z⟩ := v
  obtain ⟨B₁,d⟩ := slots_pull c e s F
  have q : Settled E (e.j X) (e.j R) (e.j K) t₁ (e.j X) B₁ := by
    refine ⟨⟨refl _,fun _ _ _ j _ => j⟩,?_⟩
    intro x x₀
    obtain ⟨y,y₀,rfl⟩ := (e.members _ _).mp x₀
    exact (d _ y₀).trans ((p _ ((slot_image c e l s _).mpr ⟨_,y₀,rfl⟩)).trans
      (dark_slots c e s l r k t₀ d y₀).symm)
  exact (settled_iff (a.up e) q ((e.mem _ _).mpr i₀)).symm.trans ((d _ i₀).trans z)

end IU13B2.Dyadic.InternalTree.Loom
