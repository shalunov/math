import B2RangeFormula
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
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}
variable {𝒥 : V.obj → Prop}
variable {p₀ : V.obj}
variable {w w' p q r₁ r₂ θ ζ₀ ζ₁ ζ₂ ω ℓ h₄ : V.obj}
variable {𝒥₀ : V.obj → Prop} {C₀ O₀ S₀ E₀ W₀ G₀ q₀ g₀ a₄ a₅ a₆ : V.obj}

variable {h k₀ t₄ η₁ η₂ t₅ G₁ : V.obj} {u' v' α' y' : N₀.obj}

variable {ℐ : V.obj → Prop} {Z₂ Z₃ Λ Γ : V.obj}

variable {C : V.obj} {𝓖 : SharpTruthFrame V U B}

theorem silverFrame.readsTuple (h : silverFrame V B 𝒥₀ i κ χ j U O₀ C₀ E₀ S₀)
    (ow : V.mem V.omega i) (mw : V.mem m V.omega) (l : risingTuple V m κ z)
    (sc : ∀ n, sharpLiteralConstructible V B (s n)) (φ : Formula) :
    atRanges V U B m z (push m (push κ s)) (atOrdered φ) ↔ sharpSat V B (push z s) φ := by
  have o := (sharp_actual_em_tail_sound h.tail).ord _ h.strip.cap
  have e := h.below _ (o.1 _ (o.1 _ h.strip.above _ ow) _ V.laws.infinity.1.1)
  have mc := sharp_literal_constructible_all_ordinals V B (ord_mem V.omega_ord mw)
  have kc := sharp_literal_constructible_all_ordinals V B o
  constructor
  · intro a
    obtain ⟨Y,y,r⟩ := h.image mw l.1 e
    have v := a Y y (fun j b => (r _).mpr ⟨j,b,(l.1.2 _ b).2⟩)
    exact (atOrdered.sat φ (h.elementary.1 _ y) mc kc sc).mp v _ (h.word mw l.1) l
      (fun x => (r x).mp)
  intro a Y y incl
  refine (atOrdered.sat φ (h.elementary.1 _ y) mc kc sc).mpr ?_
  intro w _ u r
  have eq : z = w := by
    apply l.same_range o mw u
    intro j b
    obtain ⟨v,t,p⟩ := r _ (incl j b)
    exact ⟨v,t,(map_at u.1 p).symm⟩
  rwa [← eq]

def pairSlots (V : ZFCModel.{0}) (B U i m κ z t₀ : V.obj) (s t : Nat → V.obj) :=
  ∀ k, V.mem (s k) U ∧ V.mem (t k) U ∧ allowedAt V B i m κ z t₀ (s k) (t k)

theorem pairSlots.cons (g : pairSlots V B U i m κ z t₀ s t)
    (q : V.mem a U) (u : V.mem b U) (r : allowedAt V B i m κ z t₀ a b) :
    pairSlots V B U i m κ z t₀ (push a s) (push b t) := by
  intro k
  cases k with
  | zero => exact ⟨q,u,r⟩
  | succ n => exact g n

theorem sameType.graph (h : silverFrame V B 𝒥₀ i κ χ j U O₀ C₀ E₀ S₀)
    (d : sameType V U C₀ S₀ B i m κ z t₀)
    (ow : V.mem V.omega i) (mw : V.mem m V.omega) (l : risingTuple V m κ z)
    (r : risingTuple V m κ t₀) (g : pairSlots V B U i m κ z t₀ s t) :
    sharpSame V B (push z s) (push t₀ t) := by
  have o := (sharp_actual_em_tail_sound h.tail).ord _ h.strip.anchor
  have k := h.segment _ h.high
  have a := o.1 _ ow _ mw
  have b := h.below _ ((sharp_actual_em_tail_sound h.tail).ord _ h.strip.cap |>.1 _ h.strip.above _ a)
  have u := (g.cons k k (.inl ⟨rfl,.inr (.inr rfl)⟩)).cons b b (.inl ⟨rfl,.inr (.inl a)⟩)
  intro φ
  have p := d.ranges h mw l r u (atOrdered φ)
  rwa [h.readsTuple ow mw l (fun n => h.elementary.1 _ (g n).1),
    h.readsTuple ow mw r (fun n => h.elementary.1 _ (g n).2.1)] at p


end IU13B2.Dyadic.InternalTree.Loom
