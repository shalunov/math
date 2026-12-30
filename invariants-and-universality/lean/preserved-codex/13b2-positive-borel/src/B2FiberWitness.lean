import B2FiberPredicates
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


open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}


variable {g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (c₀ : fiberModel V η H σ H' A B X T f I K Z P E F W p ℓ)

def fiberAlter (V : ZFCModel.{0}) (n X s t i : V.obj) :=
  V.Map s n X ∧ V.Map t n X ∧
  ∀ h, V.mem h n → h ≠ i → ∃ y, V.atPair s h y ∧ V.atPair t h y

theorem fiberAlter.iff : fiberAlter V n X x y i ↔ column V n X x y i := by
  constructor
  · rintro ⟨a,b,c⟩
    refine ⟨a,b,fun _ u z => ?_⟩
    obtain ⟨_,l,r⟩ := c _ u z
    exact (map_at a l).trans (map_at b r).symm
  rintro ⟨a,b,c⟩
  refine ⟨a,b,fun _ u z => ⟨_,(a.2 _ u).2,?_⟩⟩
  rw [c _ u z]
  exact (b.2 _ u).2

theorem fiberAlter.witness (u : codes V n X U) (m : V.Map g₀ D U)
    (q : IU13B1.Large.project V n X Y i Z₀) :
    ∃ g, V.Map g D U ∧ ∀ x, V.mem x D →
      column V n X (V.app g₀ x) (V.app g x) i ∧
      (V.mem (V.app g₀ x) Z₀ ↔ V.mem (V.app g x) Y) := by
  obtain ⟨R,r⟩ := V.relate D U (push g₀ (push n (push X (push i (push Z₀ (V.env Y))))))
    (fun s => ∃ y, V.atPair (s 2) (s 0) y ∧ fiberAlter V (s 3) (s 4) y (s 1) (s 5) ∧
      (V.mem y (s 6) ↔ V.mem (s 1) (s 7))) (by unfold fiberAlter; sets16410)
  change V.Rel D U R (fun x t => ∃ y, V.atPair g₀ x y ∧ fiberAlter V n X y t i ∧
    (V.mem y Z₀ ↔ V.mem t Y)) at r
  obtain ⟨g,l,p'⟩ := select r (fun x a => by
    obtain ⟨b,t⟩ := m.2 _ a
    by_cases yes : V.mem (V.app g₀ x) Z₀
    · obtain ⟨z,e,c⟩ := (q _).mp yes
      exact ⟨_,(u _).mpr c.2.1,_,t,fiberAlter.iff.mpr c,⟨fun _ => e,fun _ => yes⟩⟩
    have id' : column V n X (V.app g₀ x) (V.app g₀ x) i :=
      ⟨(u _).mp b,(u _).mp b,fun _ _ _ => rfl⟩
    exact ⟨_,b,_,t,fiberAlter.iff.mpr id',⟨fun a => (yes a).elim,
      fun e => (q _).mpr ⟨_,e,id'⟩⟩⟩)
  refine ⟨_,l,?_⟩
  intro x a
  obtain ⟨y,z,d,e⟩ := p' _ a
  rw [map_at m z]
  exact ⟨fiberAlter.iff.mp d,e⟩


end IU13B2.Dyadic.InternalTree.Loom
