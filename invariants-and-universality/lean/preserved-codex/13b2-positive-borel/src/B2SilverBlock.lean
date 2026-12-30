import B2TupleSpread
import SharpActualEMSilverSelectors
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

theorem silverTail (h : silverHolds V (silverEvery sharpEMTheta)) (o : V.Ordinal β)
    (z : V.sub B β) :
    ∃ w, silverAt V sharpEMTheta B w ∧ sharpEMTailTest V B (sharpEMWordPoint V B w) := by
  obtain ⟨w,e⟩ := (silver_every _ _).mp h B
  have v := (sharp_actual_em_theta_at _ _ _).mp e
  exact ⟨w,e,v.elim And.right (fun k => (k.1 ⟨β,o,z⟩).elim)⟩

theorem silverAbove (h : sharpEMTailTest V B 𝒥₀) (o : V.Ordinal β) :
    ∃ i, 𝒥₀ i ∧ V.mem β i := by
  obtain ⟨f,_,_,e,_⟩ := h.2.1 V.omega β V.omega_ord o
  exact ⟨_,e _ V.laws.infinity.1.1⟩

structure silverStrip (V : ZFCModel.{0}) (J : V.obj → Prop) (i κ χ : V.obj) : Prop where
  anchor : J i
  cap : J κ
  above : V.mem i κ
  strip : longStrip V χ κ
  points : ∀ z, V.mem z χ → J z ∧ V.mem i z

theorem silverStrip.make (h : sharpEMTailTest V B 𝒥₀) (l : 𝒥₀ i) :
    ∃ κ χ, silverStrip V 𝒥₀ i κ χ := by
  have v := (sharp_actual_em_tail_sound h).ord _ l
  have o := V.laws.omegaOne_spec.1.1
  obtain ⟨f,A,m,r,z⟩ := h.2.1 _ i (ordinal_succ_native o) v
  have b := (V.mem_succ V.omegaOne V.omegaOne).mpr (.inr rfl)
  have t : V.sub V.omegaOne (V.succ V.omegaOne) := fun _ k =>
    (V.mem_succ _ _).mpr (.inl k)
  obtain ⟨g,u,w⟩ := restrict_map m t
  obtain ⟨χ,_,a,e⟩ := coloredRange u
  have eq (n) (s₁ : V.mem n V.omegaOne) : V.app g n = V.app f n :=
    (map_at m (show V.atPair f n (V.app g n) from w _ (u.2 _ s₁).2)).symm
  refine ⟨_,χ,l,(r _ b).1,(r _ b).2,⟨?_,g,a,?_⟩,?_⟩
  · intro x c
    obtain ⟨n,q,rfl⟩ := e _ c
    rw [eq _ q]
    exact z _ _ (t _ q) b q
  · intro x y j k d
    rw [eq _ j,eq _ k]
    exact z _ _ (t _ j) (t _ k) d
  intro x c
  obtain ⟨n,q,rfl⟩ := e _ c
  rw [eq _ q]
  exact r _ (t _ q)

end IU13B2.Dyadic.InternalTree.Loom
