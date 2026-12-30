import B2LowerRangeFixed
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


variable {s₁ : returnData V} {C g₁ : V.obj}
variable (r' : supportBase s₁ X B j Y N e C μ ℓ η)
variable (d₁ : comparedSpan V X B j s₁.K s₁.I e A T p i g₁)

include r' d₁ in
theorem supportBase.cutback (l : clipLaw V X V.omega) :
    V.app i C = s₁.B ∧ (∀ x, V.mem x C → V.app i x = V.app s₁.f x) ∧
      ∀ x, V.mem x s₁.B → V.mem x T ∧ V.app g₁ x = V.app e x := by
  have u := r'.selected
  have c := d₁.collapse
  have ri := d₁.returnMap
  have jt := (d₁.forward.map.2 _ r'.cut).1
  have gi := (d₁.arrows _ r'.cut).trans r'.image
  have read (x) (m : V.mem x s₁.B) : V.mem x T ∧ V.app g₁ x = V.app e x := by
    have y := r'.before d₁ m
    have z := d₁.read _ y
    have w := (c.map.2 _ y).1
    rw [r'.fixed d₁ l m] at z w
    exact ⟨w,z⟩
  refine ⟨?_,?_,read⟩
  · apply V.laws.ext
    intro x
    constructor
    · intro m
      have t := ri.tx _ jt _ m
      have n := (ri.member t jt).mpr m
      rw [gi] at n
      obtain ⟨z,a,h⟩ := r'.after d₁ l (d₁.low.2 _ t).1 n
      rwa [← ri.inj _ _ (read _ a).1 t ((read _ a).2.trans h)]
    intro m
    obtain ⟨a,h⟩ := read _ m
    apply (ri.member a jt).mp
    rw [h,gi]
    exact (u.image.mem_iff (u.issuer.trans _ r'.target _ m) r'.target).mpr m
  intro x m
  obtain ⟨a,h⟩ := read _ (r'.lower.bridge.arrow.1.2 _ m).1
  have mx := u.source.trans _ r'.cut _ m
  exact ri.inj _ _ (d₁.forward.map.2 _ mx).1 a
    ((d₁.arrows _ mx).trans ((r'.agrees _ m).trans h.symm))

end IU13B2.Dyadic.InternalTree.Loom
