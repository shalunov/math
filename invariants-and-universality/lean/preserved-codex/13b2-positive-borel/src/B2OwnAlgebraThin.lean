import B2OwnAlgebraSlice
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


def thinner (V : ZFCModel.{0}) (x t y : V.obj) :=
  ∃ p f q, x = V.ordered p f ∧ shortComposite V p t q ∧ V.atPair f q y

theorem thinner.table (q : V.Product D W Q) (K : V.obj) :
    ∃ L, graphSections V K D W Q L (thinner V) := by
  obtain ⟨_,r⟩ := V.relate K Q (V.env W) (fun s =>
    ∃ t y, s 1 = V.ordered t y ∧ thinner V (s 0) t y) (by unfold thinner shortComposite; sets16410)
  exact graphSections.build q r

theorem thinner.apply (r : graphSections V K (V.power D) W Q L (thinner V))
    (d : V.Product V.omega κ D) (b : V.mem (V.ordered p f) K)
    (n₀ : V.mem n V.omega) (i : risingTuple V m n p) (u : wordOperation V κ W m f) :
    wordOperation V κ W n (V.app L (V.ordered p f)) ∧
    ∀ t q, risingTuple V n κ t → risingTuple V m κ q → shortRealizes V m p t q →
      V.app (V.app L (V.ordered p f)) t = V.app f q := by
  have y (t) (h : risingTuple V n κ t) := i.sampleRows h
  have l : ∀ t, risingTuple V n κ t → ∀ q, risingTuple V m κ q → shortComposite V p t q →
      soleValue V (V.app L (V.ordered p f)) t (V.app f q) := by
    intro t h q a k
    have j := r.2 _ b _ (finiteWord.bound d n₀ h.1)
    have v := u _ a
    refine ⟨(j _).mpr ⟨v.1,p,f,q,rfl,k,v.2.1⟩,?_⟩
    intro w e
    obtain ⟨_,p',f',q',eq,k',o⟩ := (j _).mp e
    obtain ⟨rfl,rfl⟩ := ordered_inj eq
    rw [k'.unique k] at o
    exact (v.2.2 _ o).symm
  constructor
  · intro t h
    obtain ⟨q,a,k,_⟩ := y _ h
    have v := l _ h _ a k
    rw [V.laws.application _ _ _ v.1 v.2]
    exact ⟨(u _ a).1,v.1,fun _ z => (v.2 _ z).symm⟩
  intro t q h a e
  obtain ⟨q',a',k,g⟩ := y _ h
  have z := V.map_ext a'.1 a.1 (fun _ v => (g _ v).trans (e _ v).symm)
  subst q'
  have v := l _ h _ a k
  exact V.laws.application _ _ _ v.1 v.2

end IU13B2.Dyadic.InternalTree.Loom
