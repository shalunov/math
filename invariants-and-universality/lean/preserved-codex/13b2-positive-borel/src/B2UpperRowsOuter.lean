import B2UpperRowsPolicy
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


theorem returnCut.outerLevel {g₀ : V.obj}
    (r : returnCut V A κ ℓ i I K E F W q B f L g₀)
    (c : subtreeCarrier V X T i κ ℓ I K Z P E F W q)
    (h : Inaccessible V σ) (a : V.mem A X) (b : V.mem σ X)
    (u : stageLevel V X σ A) (v : stageTower V X) (s : segmentTower V X V.omega)
    (o : V.Ordinal w) (m : V.mem w B) (d : V.mem D B) (z : stageLevel V B w D) :
    V.mem D T ∧ stageLevel V T w D := by
  have n := c.trans _ b _ h.2.1
  obtain ⟨v₀,o₀,w₀,g,l,p⟩ := r.segment c.arrow c.trans c.target a b h u
  have t := (stageTower.shift c.arrow c.trans c.target n).mp v
  have H := (segmentTower.shift c.arrow c.trans c.target n).mp s _ v₀ o₀ w₀ g _ l p
  obtain ⟨D',k,e,_⟩ := t _ (c.target _ l _ m) o
  obtain ⟨x,y⟩ := (H.2 _ m o).2 _ k e
  rw [H.1.unique m o d z x y]
  exact ⟨k,e⟩

theorem seedReading.raise {g₀ : V.obj}
    (s : seedReading V f I E)
    (x : V.isTrans X) (m : V.mem A X) (e : V.Map E (V.power K) (V.power I))
    (a : V.Map f A B) (b : V.Map g₀ X T) (u : ∀ y, V.mem y A → V.app f y = V.app g₀ y)
    (w : V.sub (V.power K) A) : seedReading V g₀ I E := by
  intro D P z
  have r := w _ (pair_domain e z).1
  obtain ⟨_,l,t⟩ := s _ _ z
  rw [← map_at a l,u _ r] at t
  exact ⟨_,(b.2 _ (x _ m _ r)).2,t⟩

end IU13B2.Dyadic.InternalTree.Loom
