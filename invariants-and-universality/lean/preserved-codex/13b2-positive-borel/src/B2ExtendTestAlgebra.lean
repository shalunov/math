import B2ExtendTestProject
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


def frontAlgebra (V : ZFCModel.{0}) (U W P Q H R : V.obj) :=
  ∀ D E, V.atPair R D E ↔
    ∃ F G, V.atPair H F G ∧ frontBlock V U P D F ∧ frontBlock V W Q E G

theorem frontAlgebra.make (V : ZFCModel.{0}) (U W P Q H : V.obj) :
    ∃ R, frontAlgebra V U W P Q H R := by
  obtain ⟨R,h⟩ := V.relate (V.power U) (V.power W) (push H (push U (push P (push W (V.env Q)))))
    (fun s => ∃ F G, V.atPair (s 2) F G ∧ frontBlock V (s 3) (s 4) (s 0) F ∧
      frontBlock V (s 5) (s 6) (s 1) G) (by unfold frontBlock Sets.sub; int16410)
  change V.Rel (V.power U) (V.power W) R (fun D E => ∃ F G, V.atPair H F G ∧
    frontBlock V U P D F ∧ frontBlock V W Q E G) at h
  refine ⟨R,fun D E => ⟨?_,?_⟩⟩
  · intro t
    obtain ⟨_,_,d,e,u⟩ := h.1 _ t
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) u
    exact (h.2 _ _ d e).mp t
  rintro ⟨F,G,r,d,e⟩
  exact (h.2 _ _ ((V.laws.power_spec _ _).mpr d.1) ((V.laws.power_spec _ _).mpr e.1)).mpr
    ⟨_,_,r,d,e⟩

end IU13B2.Dyadic.InternalTree.Loom
