import B2OwnPlayMatch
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


variable {D₀ D₁ S₁ S₂ : V.obj}
variable {M₁ M₂ J₁ J₂ T₁ T₂ k₁ k₂ x₁ y₁ z₁ z₂ X₁ X₂ o₀ o₁ o₂ : V.obj}

variable {XX MM : a₀.ext.obj}

theorem boardRun.track
    (p₀ : boardRun a₀.ext (a₀.emb.j (V.app a₀.H δ)) XX (a₀.emb.j Q) LL ee oo bb states)
    (z : boardMenu a₀.ext (a₀.emb.j δ) (a₀.emb.j (V.app a₀.H δ))
      (a₀.emb.j S₁) (a₀.emb.j S₂) (a₀.emb.j d) states RR)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (g₀ : gamePath a₀.ext states (boardStart a₀.ext) ee oo yy PP)
    (o : playRead a₀.ext false PP bb xx)
    (i : a₀.ext.Map II a₀.ext.omega a₀.ext.omega)
    (s : ∀ k, a₀.ext.mem k a₀.ext.omega →
      LeastLegal a₀.ext RR a₀.F (a₀.ext.app PP k) (a₀.ext.app II k) ∧
      a₀.ext.app LL (a₀.ext.app PP k) = a₀.ext.app a₀.F (a₀.ext.app II k)) :
    ∃ J M, menuTrack a₀ S₁ S₂ d Q xx yy RR PP II J M ∧
      ∀ k, a₀.ext.mem k a₀.ext.omega →
        a₀.ext.app M k = a₀.ext.app LL (a₀.ext.app PP k) := by
  obtain ⟨M,J,m,j,l⟩ := p₀.histories g₀ o
  have h := p₀.prefixes g₀ o m j (fun _ w => (l _ w).1)
  refine ⟨J,M,⟨i,m,j,fun _ w => (l _ w).2.1.trans (s _ w).2,fun _ w => (s _ w).1,
    fun _ w => (l _ w).2.2,?_⟩,fun _ w => (l _ w).2.1⟩
  intro k a w b
  obtain ⟨_,_,_,_,v,p,q⟩ := p₀.lines g₀ o _ w
  obtain ⟨_,_,t⟩ := p₀.current g₀ w v
  exact z.trace g₀.1 (lift_map a₀.emb d₀.1) v t.valid (h _ w) p q m j b

end IU13B2.Dyadic.InternalTree.Loom
