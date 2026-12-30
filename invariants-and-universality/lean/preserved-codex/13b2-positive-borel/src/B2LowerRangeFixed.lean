import B2LowerRangeAfter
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
theorem supportBase.fixed (l : clipLaw V X V.omega) (m : V.mem x s₁.B) :
    V.app p (V.app e x) = x := by
  have u := r'.selected
  have t := u.issuer.trans _ r'.target
  have b := r'.lower.bridge.target
  have h {x} (m : V.mem x s₁.B) := r'.before d₁ m
  have em := innerEmbedding.ofFull u.image u.issuer.trans u.target
  have c := d₁.collapse
  obtain ⟨R,d⟩ := V.cut s₁.B (push e (V.env p))
    (fun s => ∃ y z, V.atPair (s 1) (s 0) y ∧ V.atPair (s 2) y z ∧ z ≠ s 0) (by int16410)
  change ∀ x, V.mem x R ↔ V.mem x s₁.B ∧ ∃ y z, V.atPair e x y ∧ V.atPair p y z ∧ z ≠ x at d
  have mem (x) (m : V.mem x s₁.B) (v : V.app p (V.app e x) ≠ x) : V.mem x R :=
    (d _).mpr ⟨m,_,_,(u.image.1.2 _ (t _ m)).2,(c.map.2 _ (h m)).2,v⟩
  by_contra ne
  obtain ⟨a,g,w⟩ := V.laws.foundation R (nonempty_set (mem _ m ne))
  obtain ⟨am,y,z,p₀,q₀,k⟩ := (d _).mp g
  rw [← map_at c.map q₀,← map_at u.image.1 p₀] at k
  have same (z) (m : V.mem z a) : V.app p (V.app e z) = z := by
    by_contra v
    exact w _ m (mem _ (b _ am _ m) v)
  apply k
  apply V.laws.ext
  intro z
  constructor
  · intro j₀
    obtain ⟨y,d₀,rfl⟩ := c.onto _ (c.target _ (c.map.2 _ (h am)).1 _ j₀)
    have y₀ := (c.mem _ _ d₀ (h am)).mp j₀
    obtain ⟨w₀,v,rfl⟩ := r'.after d₁ l d₀ (em.transitive r'.target b _
      ((em.member (t _ am) r'.target).mpr am) _ y₀)
    have v₀ := (em.member (t _ v) (t _ am)).mp y₀
    rwa [same _ v₀]
  intro n
  have m₀ := b _ am _ n
  have m₁ := (c.mem _ _ (h m₀) (h am)).mpr ((em.member (t _ m₀) (t _ am)).mpr n)
  rwa [same _ n] at m₁

end IU13B2.Dyadic.InternalTree.Loom
