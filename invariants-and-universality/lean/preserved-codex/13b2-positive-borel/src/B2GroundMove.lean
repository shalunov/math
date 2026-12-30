import B2GroundPrefix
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

def onCone (_M : Presentation O) (p A : V.obj) :=
  ∀ q, V.mem q A ↔ IU11121.Forcing.Refines O q p

theorem onCone.make (M : Presentation O) (p : V.obj) :
    ∃ A, onCone M p A := by
  obtain ⟨A,h⟩ := V.cut M.carrier (push M.edges (V.env p))
    (fun s => V.atPair (s 1) (s 0) (s 2)) (by int16410)
  exact ⟨A,fun q => (h _).trans ⟨fun s₁ => (M.edge _ _).mp s₁.2,
    fun s₁ => ⟨(M.valid _).mpr s₁.1,(M.edge _ _).mpr s₁⟩⟩⟩

def coneList (_M : Presentation O) (p Y : V.obj) :=
  ∀ D, V.mem D Y → ∀ q, IU11121.Forcing.Refines O q p →
    ∃ r, IU11121.Forcing.Refines O r q ∧ V.mem r D

def nextRowAt (V : ZFCModel.{0}) (C₀ E b Y I a z : V.obj) :=
  ∃ i j q r, a = V.ordered i q ∧ z = V.ordered j r ∧ rightAfter V i j ∧
    V.atPair E r q ∧ (∀ D, V.mem D Y → V.atPair I D i → V.mem r D) ∧
    ∃ u, prefixAt V C₀ E b r i u

theorem nextRowAt.make [Countable V.obj] (b : V.obj) (l : coneList M p Y)
    (m : V.Map I Y V.omega) (h : V.InjOn I Y) (e : onCone M p A)
    (k : V.Product V.omega A K) :
    ∃ f, V.Map f K K ∧ ∀ a, V.mem a K →
      nextRowAt V M.carrier M.edges b Y I a (V.app f a) := by
  obtain ⟨R,d⟩ := V.relate K K (push M.carrier (push M.edges (push b (push Y (V.env I)))))
    (fun s => nextRowAt V (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1))
    (by
      unfold nextRowAt rightAfter
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      apply ZFCModel.D.both
      · int16410
      apply ZFCModel.D.both
      · int16410
      apply ZFCModel.D.both
      · int16410
      apply ZFCModel.D.both
      · int16410
      apply ZFCModel.D.both
      · int16410
      apply ZFCModel.D.some
      apply prefixAt.definable)
  change V.Rel K K R (nextRowAt V M.carrier M.edges b Y I) at d
  apply select d
  intro a u
  obtain ⟨i,q,t,w,rfl⟩ := (k _).mp u
  have v := (e _).mp w
  obtain ⟨q₀,x,s₁,v₀⟩ := fixesPrefix.dense M b t v.1
  obtain ⟨r,s₂,t₀⟩ : ∃ r, IU11121.Forcing.Refines O r q₀ ∧
      ∀ D, V.mem D Y → V.atPair I D i → V.mem r D := by
    by_cases hit : ∃ D, V.mem D Y ∧ V.atPair I D i
    · obtain ⟨D,j,g₀⟩ := hit
      obtain ⟨r,z,c⟩ := l _ j _ (s₁.trans v)
      exact ⟨r,z,fun D' j' g' => h _ _ j j' ((map_at m g₀).trans (map_at m g').symm) ▸ c⟩
    exact ⟨q₀,⟨s₁.1,s₁.1,O.refl _ s₁.1⟩,fun D j g' => (hit ⟨D,j,g'⟩).elim⟩
  have hr := s₂.trans s₁
  exact ⟨_,(k _).mpr ⟨_,_,V.laws.infinity.1.2 _ t,(e _).mpr (hr.trans v),rfl⟩,
    _,_,_,r,rfl,rfl,rightAfter.iff.mpr rfl,(M.edge _ _).mpr hr,t₀,x,v₀.down s₂⟩

end IU13B2.Dyadic.InternalTree.Loom
