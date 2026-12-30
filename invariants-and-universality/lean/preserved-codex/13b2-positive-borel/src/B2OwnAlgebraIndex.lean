import B2OwnAlgebraRules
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


theorem graphBank.thin (d : V.Product V.omega κ D) (q : V.Product (V.power D) W Q)
    (k : V.Product V.omega V.omega K) :
    ∃ L, ∀ B A, graphBank V B Q A → orderedClosed V B →
      V.sub (V.power K) B → takesValues V B L → wordIndexed V κ W A := by
  obtain ⟨Y,y⟩ := V.cartesian (V.power K) (V.power Q)
  obtain ⟨L,r⟩ := thinner.table q Y
  refine ⟨L,?_⟩
  intro B A t z s e m n p f a b i u v
  have m' : V.Map p m V.omega :=
    ⟨i.1.1,fun _ w => ⟨V.omega_ord.1 _ b _ (i.1.2 _ w).1,(i.1.2 _ w).2⟩⟩
  obtain ⟨g,h⟩ := (t _).mp u
  have u' := finiteWord.bound k a m'
  have v' := (product_entry y _ _).mpr ⟨u',h⟩
  exact ⟨_,t.image e r.1 v' (z _ _ (s _ u') g),thinner.apply r d v' b i v⟩

theorem omegaOneGood.parametersAbove (p : omegaOneGood V κ) (h : Inaccessible V κ)
    (v : levels V κ H) (k : V.Product V.omega V.omega K) (u : V.mem γ κ) :
    ∃ i, V.mem i κ ∧ V.mem γ i ∧ orderedClosed V (V.app H i) ∧
      V.sub V.omega (V.app H i) ∧ V.sub (V.power K) (V.app H i) := by
  obtain ⟨j,d,a,b⟩ := p.above h h.2.1
  obtain ⟨l,t,y,z⟩ := p.upper h d u
  obtain ⟨i,g,r,c⟩ := p.above h t
  have o := h.1.1
  have ji := o.2.1 _ g _ r _ y
  have wi := o.2.1 _ g _ ji _ a
  have nj : V.sub V.omega (V.app H j) :=
    fun _ m => v.ordinals o (below_top d) _ (o.2.1 _ d _ a _ m)
  refine ⟨i,g,o.2.1 _ g _ r _ z,fun _ _ => c.ordered o wi g v,
    fun _ m => v.mono o (below_top g) ji _ (nj _ m),?_⟩
  intro x m
  refine (v.2 _ (below_top g) _).mpr ⟨j,ji,?_⟩
  intro w s
  obtain ⟨a',b',y',z',rfl⟩ := (k _).mp ((V.laws.power_spec _ _).mp m _ s)
  exact b.ordered o a d v (nj _ y') (nj _ z')

end IU13B2.Dyadic.InternalTree.Loom
