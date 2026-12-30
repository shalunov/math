import B2CofinalRange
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

include c₀ in
theorem fiberModel.agree (l : subtreeQuotient V A B f I K E F L q)
    (inc : V.sub L W) (sub : V.sub A X) (d : fiberConstants V X T K p j)
    (m : V.mem y L) : V.app p y = V.app q y := by
  have h := c₀.quotient d
  obtain ⟨R,r⟩ := V.cut T (push L (push p (V.env q))) (fun s =>
    ∃ x y, V.mem x (s 1) ∧ V.atPair (s 2) x (s 0) ∧ V.atPair (s 3) x y ∧ s 0 ≠ y) (by int16410)
  change ∀ a, V.mem a R ↔ V.mem a T ∧ ∃ x y, V.mem x L ∧ V.atPair p x a ∧ V.atPair q x y ∧ a ≠ y at r
  have enters : ∀ x, V.mem x L → V.app p x ≠ V.app q x → V.mem (V.app p x) R :=
    fun _ u n => (r _).mpr ⟨(h.map.2 _ (inc _ u)).1,_,_,u,(h.map.2 _ (inc _ u)).2,
      (l.map.2 _ u).2,n⟩
  by_contra ne
  have ex := enters _ m ne
  obtain ⟨a,e,w⟩ := V.laws.foundation R (by
    rintro rfl
    exact V.laws.empty_spec _ ex)
  obtain ⟨_,x,b,u,t,s,z⟩ := (r _).mp e
  rw [← map_at h.map t] at w z
  rw [← map_at l.map s] at z
  have same : ∀ i, V.mem i L → V.mem (V.app p i) (V.app p x) → V.app p i = V.app q i := by
    intro i v y'
    by_contra n
    exact w _ y' (enters _ v n)
  apply z
  apply V.laws.ext
  intro b'
  constructor
  · intro y'
    obtain ⟨i,v,rfl⟩ := c₀.back l inc sub u y'
    rw [same i v y']
    exact (l.rule v u).mp ((h.rule (inc _ v) (inc _ u)).mpr y')
  intro y'
  obtain ⟨i,v,rfl⟩ := l.onto _ (c₀.base.target _ (l.map.2 _ u).1 _ y')
  have ap := (h.rule (inc _ v) (inc _ u)).mp ((l.rule v u).mpr y')
  rw [← same i v ap]
  exact ap


end IU13B2.Dyadic.InternalTree.Loom
