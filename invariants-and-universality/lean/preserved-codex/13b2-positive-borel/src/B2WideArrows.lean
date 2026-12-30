import B2WideOrdinals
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



theorem chartSmall.stageCount (b : chartSmall V X) (t : V.isTrans X) (o : V.mem V.omega X)
    (c : Count V A) (w : V.mem A X) : stageCount V X A := by
  obtain ⟨g,m,h⟩ := c
  exact ⟨w,_,b.map ⟨_,m,h⟩ (t _ w) m (t _ o),m,h⟩

theorem chartSmall.stageChart (b : chartSmall V X) (t : V.isTrans X) (o : V.mem V.omega X)
    (u : V.isTrans D) (c : Count V D) (e : Elementary V D X i) : stageChart V D X i := by
  obtain ⟨s',m⟩ := b.contains u c
  exact ⟨u,t,e,b.stageCount t o (chartCount.graph c e.1)
    (b.map c s' e.1 (fun _ w => w)),b.stageCount t o c m⟩

theorem stageLevel.arrow (p : stageLevel V X α D)
    (r : stageRegular V X α) (o : V.Ordinal α) (w : V.mem V.omega α)
    (a : V.isTrans X) (u : V.mem α X) (d : V.mem D X)
    (c : chartSmall V X) (t : V.isTrans D) (q : V.isTrans Q)
    (h : Count V Q) (e : Elementary V Q D i) : stageChart V Q D i :=
  (p.countable r o w a u d c).stageChart t (p.ordinalSub o a u _ w) q h e

end IU13B2.Dyadic.InternalTree.Loom
