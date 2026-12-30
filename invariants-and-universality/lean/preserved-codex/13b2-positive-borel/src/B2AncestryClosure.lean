import B2AncestryBank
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


def pathTable (V : ZFCModel.{0}) (L D E J : V.obj) :=
  ∀ i k f, StageArrow V J i k f ↔ pathStep V V.omega L D E J i k f

theorem pathTable.build (m : V.Map L V.omega U) (D E : V.obj) :
    ∃ J F, pathTable V L D E J ∧ ∀ i k f, StageArrow V J i k f → V.mem f F := by
  obtain ⟨F,w⟩ := pathBound.allMaps (D:=D) (E:=E) m
  obtain ⟨X,u⟩ := V.cartesian V.omega V.omega
  obtain ⟨A,y⟩ := V.cartesian X F
  have a : closeSteps V V.omega L D E A := by
    intro i k f h
    obtain ⟨b,c,d⟩ := w _ _ _ _ h
    exact ⟨_,rfl,(product_entry y _ _).mpr ⟨(product_entry u _ _).mpr ⟨b,c⟩,d⟩⟩
  have t : pathBound V F (everyPath V V.omega L D E) := by
    intro i k f h
    obtain ⟨_,rfl,g⟩ := h _ a
    obtain ⟨p,q⟩ := (product_entry y _ _).mp g
    exact ⟨((product_entry u _ _).mp p).1,((product_entry u _ _).mp p).2,q⟩
  obtain ⟨J,v⟩ := pathBound.present
    (fun s => everyPath V (s 0) (s 1) (s 2) (s 3))
    (push V.omega (push L (push D (V.env E)))) (by
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      apply ZFCModel.D.both
      · sets16410
      apply everyPath.definable) t
  have c : closeSteps V V.omega L D E J := by
    intro i k f h
    apply (v _ _ _).mpr
    intro Q b
    exact b _ _ _ (h.mono (fun i k f r => (v i k f).mp r Q b))
  obtain ⟨K,r⟩ := pathBound.present
    (fun s => pathStep V (s 0) (s 1) (s 2) (s 3) (s 4))
    (push V.omega (push L (push D (push E (V.env J))))) (by
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      apply ZFCModel.D.both
      · sets16410
      apply pathStep.definable) (w J)
  have d : closeSteps V V.omega L D E K := fun i k f b =>
    (r _ _ _).mpr (b.mono (fun i k f e => c i k f ((r _ _ _).mp e)))
  exact ⟨J,F,fun i k f => ⟨fun p => (r _ _ _).mp ((v _ _ _).mp p _ d),c i k f⟩,
    fun i k f p => (t i k f ((v _ _ _).mp p)).2.2⟩

end IU13B2.Dyadic.InternalTree.Loom
