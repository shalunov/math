import B2RosterCopyBack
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


variable {C : V.obj}
theorem supportedGraph.part (u₀ : supportedGraph V X D j y u C B)
    (m : V.Map y D T) (s' : V.sub A D) (a : V.Map f A Y)
    (v : ∀ x, V.mem x A → V.app f x = V.app y x) :
    supportedGraph V X A j f u C B := by
  intro x z
  obtain ⟨t,b,p₀,e₀,r,g,w,h,l,c,d,o,n⟩ := u₀ _ (s' _ z)
  refine ⟨_,b,_,e₀,r,_,w,_,_,c,?_,o,n⟩
  rw [← map_at m d,← v _ z]
  exact (a.2 _ z).2

def rosterMatch (V : ZFCModel.{0}) (X T T' i i' β π u B : V.obj) :=
  chartSmall V T' ∧
  ∃ j g, Elementary V T T' j ∧ Elementary V (V.app β T') T g ∧
    (∀ z, V.mem z X → V.app j (V.app i z) = V.app i' z) ∧
    (∀ x, V.mem x (V.app β T') → V.app j (V.app g x) = V.app π x) ∧
    (∀ x, V.mem x (V.app β B) → V.mem x (V.app β T') ∧ V.app g x = V.app u x) ∧
    V.mem g T ∧
    ∀ Q, V.mem Q (V.app β T') → V.isTrans Q → (∃ x, V.mem x Q) →
      ∀ p, Elementary V Q (V.app g Q) p → (∀ x, V.mem x Q → V.app p x = V.app g x) →
        V.mem p T

end IU13B2.Dyadic.InternalTree.Loom
