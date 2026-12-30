import B2CofinalPairs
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
theorem fiberModel.pairRead (i : fiberIndex V I K f a D)
    (m : V.Map g₀ D X) (n : V.Map g₁ D X) (h : V.Map g₂ D X)
    (eq : ∀ x, V.mem x D → V.atPair (V.app g₂ x) (V.app g₀ x) (V.app g₁ x)) :
    V.atPair (fiberValue V p g₂ a) (fiberValue V p g₀ a) (fiberValue V p g₁ a) := by
  obtain ⟨u,l,b,e⟩ := c₀.pairs i m m
  obtain ⟨v,r,k,t⟩ := c₀.pairs i m n
  obtain ⟨w,d,c,z⟩ := c₀.pairs i l r
  rw [e,t] at z
  change fiberValue V p w a = V.ordered (fiberValue V p g₀ a) (fiberValue V p g₁ a) at z
  change V.mem (V.ordered (fiberValue V p g₀ a) (fiberValue V p g₁ a)) (fiberValue V p g₂ a)
  rw [← z]
  refine (c₀.memHit i d h).mpr ⟨D,fun _ s' => s',i.hit,fun x y => iff_of_true y ?_⟩
  dsimp only
  rw [c _ y,b _ y,k _ y]
  exact eq _ y

include c₀ in
theorem fiberModel.highRead (l : subtreeQuotient V A B f I K E F L q)
    (inc : V.sub L W) (sub : V.sub A X) (span : NominalSpan V A B f I)
    (d : fiberConstants V X T K p j) (i : fiberIndex V I K f a D) (m : V.Map g₀ D X) :
    V.atPair (V.app j g₀) a (fiberValue V p g₀ a) := by
  obtain ⟨u,n,h,k⟩ := c₀.seed l inc sub span i
  have r := c₀.highRow i.sub m
  obtain ⟨v,t,b⟩ := IU1796.History.constant_graph D r
  have e := c₀.pairRead i n m t (by
    intro x y
    rw [b _ y,h _ y]
    exact (m.2 _ y).2)
  rwa [k,c₀.constantCompare d i t r b] at e


end IU13B2.Dyadic.InternalTree.Loom
