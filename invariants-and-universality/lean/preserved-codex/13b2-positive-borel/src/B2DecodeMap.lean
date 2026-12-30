import B2DecodeRank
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



theorem sizeOfGraph (m : V.Map f A B) : V.AtMost f A := by
  obtain ⟨D,d⟩ := V.relate f A (V.env A)
    (fun s => ∃ y, s 0 = V.ordered (s 1) y) (by sets16410)
  change V.Rel f A D (fun p i => ∃ y, p = V.ordered i y) at d
  obtain ⟨u,v,r⟩ := select d (by
    intro p w
    obtain ⟨i,t,rfl⟩ := m.1 _ w
    exact ⟨_,t,_,rfl⟩)
  refine ⟨_,v,?_⟩
  intro x y t l e
  obtain ⟨i,a₀⟩ := r _ t
  obtain ⟨j,b⟩ := r _ l
  rw [← e] at b
  have a : V.atPair f (V.app u x) j := by unfold IU16410.Sets.atPair; rw [← b]; exact l
  have z : V.atPair f (V.app u x) i := by unfold IU16410.Sets.atPair; rw [← a₀]; exact t
  exact a₀.trans ((congrArg (V.ordered _) ((map_at m z).symm.trans (map_at m a))).trans b.symm)

theorem regularMapInside (v : levels V θ H) (h : V.Cofinality θ θ)
    (w : V.mem V.omega θ) (k : V.mem a θ)
    (m : V.Map f A B) (c : V.AtMost A a)
    (x : V.mem A (V.app H θ)) (y : V.mem B (V.app H θ)) :
    V.mem f (V.app H θ) := by
  have t := v.trans h.1.1 (at_top _ _)
  apply wideRank k h v _ (ZFCModel.trans (sizeOfGraph m) c)
  intro p l
  obtain ⟨i,r,rfl⟩ := m.1 _ l
  exact (chartSmall.regular w h v).ordered (t _ x _ r) (t _ y _ (m.2 _ r).1)

end IU13B2.Dyadic.InternalTree.Loom
