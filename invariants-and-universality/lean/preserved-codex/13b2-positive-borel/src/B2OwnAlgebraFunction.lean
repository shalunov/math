import B2OwnAlgebraThin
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


def pointwiseRule (V : ZFCModel.{0}) (R x t y : V.obj) :=
  ∃ f g a b c, x = V.ordered f g ∧ V.atPair f t a ∧ V.atPair g t b ∧
    c = V.ordered a b ∧ V.atPair R c y

theorem pointwiseRule.table (q : V.Product D W Q) (K R : V.obj) :
    ∃ L, graphSections V K D W Q L (pointwiseRule V R) := by
  obtain ⟨_,r⟩ := V.relate K Q (V.env R) (fun s =>
    ∃ t y, s 1 = V.ordered t y ∧ pointwiseRule V (s 2) (s 0) t y)
    (by unfold pointwiseRule; sets16410)
  exact graphSections.build q r

theorem pointwiseRule.action (p : V.Product W W P) (m : V.Map R P W)
    (r : graphSections V K (V.power D) W Q L (pointwiseRule V R))
    (d : V.Product V.omega κ D) (b : V.mem (V.ordered f F) K)
    (w : V.mem n V.omega) (u : wordOperation V κ W n f) (v : wordOperation V κ W n F) :
    wordOperation V κ W n (V.app L (V.ordered f F)) ∧
      ∀ t, risingTuple V n κ t →
        V.atPair R (V.ordered (V.app f t) (V.app F t)) (V.app (V.app L (V.ordered f F)) t) := by
  have a t (s : risingTuple V n κ t) :=
    (product_entry p _ _).mpr ⟨(u _ s).1,(v _ s).1⟩
  obtain ⟨k,e⟩ := graphSections.operation r d b w
    (fun t => V.app R (V.ordered (V.app f t) (V.app F t))) (by
      intro t s
      refine ⟨(m.2 _ (a _ s)).1,?_⟩
      intro y
      constructor
      · rintro ⟨f',g',i,j,c,h,l,l',rfl,z⟩
        obtain ⟨rfl,rfl⟩ := ordered_inj h
        rw [(u _ s).2.2 _ l,(v _ s).2.2 _ l']
        exact (map_at m z).symm
      rintro rfl
      exact ⟨f,F,_,_,_,rfl,(u _ s).2.1,(v _ s).2.1,rfl,(m.2 _ (a _ s)).2⟩)
  refine ⟨k,?_⟩
  intro t s
  rw [e _ s]
  exact (m.2 _ (a _ s)).2

end IU13B2.Dyadic.InternalTree.Loom
