import B2DecodePaired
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



theorem localMove.uncode (r : localMove V δ W H κ ℓ θ R Y j (V.app W σ))
    (st : exactStrength V δ W ℓ r.T)
    (h : Inaccessible V η) (m : V.mem η ℓ) (k₀ : V.mem k η)
    (s' : Inaccessible V σ) (l : V.mem ℓ σ) (e : V.mem σ δ)
    (o : V.Ordinal w)
    (u : cofinalReturn V r.T (V.app W η) (V.app W σ) (V.app W δ) k w) :
    codedReturn V r.T (V.app W η) (V.app W σ) (V.app W δ) k w := by
  have p := r.issuer.v
  have a := r.issuer.h.1.1
  have b := s'.1.1.1 _ l _ m
  have y := a.1 _ e _ b
  obtain ⟨F,f⟩ := p.restrict a y
  obtain ⟨U,d⟩ := p.restrict a e
  have v : scaleCodes V (V.app W σ) := by
    rw [p.agree d a (below_top e) (at_top _ _)]
    exact scaleCodes.rank s' d
  have t : V.mem (V.app W η) (V.app W ℓ) :=
    (p.2 _ (below_top st.2.1) _).mpr ⟨_,m,fun _ z => z⟩
  exact u.code h f (p.agree f a (below_top y) (at_top _ _)) k₀ o v
    ((p.2 _ (below_top e) _).mpr ⟨_,b,fun _ z => z⟩) r.step (st.2.2.1 _ t)

end IU13B2.Dyadic.InternalTree.Loom
