import B2KernelCharts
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



structure fiberCharts (V : ZFCModel.{0}) (A U B p q g : V.obj) : Prop where
  mid : V.Map p A U
  top : V.Map q A U
  down : V.Map g U A
  above : ∀ x y, V.mem x B → V.mem y A → (V.mem (V.app p x) (V.app q y) ↔ V.mem x y)
  below : ∀ i x, V.mem i U → V.mem x B → (V.mem i (V.app p x) ↔ V.mem (V.app g i) x)

theorem pairedEnvelope.charts (h : Inaccessible V η) (v : levels V η H)
    (tr : V.isTrans A) (e : pairedEnvelope V A (V.app H η) x y B P) :
    ∃ p q g, fiberCharts V A (V.app H η) B p q g := by
  obtain ⟨j,c,n⟩ := e.bound
  obtain ⟨f,m,b⟩ := profileAt.graph c A
  obtain ⟨p,a,r⟩ := fiberImage.make m A
  obtain ⟨q,l,t⟩ := fiberImage.make a B
  obtain ⟨g,u,d⟩ := r.decode m a tr e.high c n b (V.app H η)
  have hi := v.trans h.1.1 (at_top _ _)
  have w := rank_power_mem h v (rank_power_mem h v e.low)
  have s' := tr _ e.high
  exact ⟨p,q,g,fixedMapUp (hi _ w) a,fixedMapUp (hi _ (rank_power_mem h v w)) l,u,
    fun _ _ k z => t.read a s' (r.injective m tr s' c n b) k z,d⟩

theorem transportGraph.total (d : V.Map p A U) (m : V.Map f D A) :
    ∃ g, V.Map g D U ∧ transportGraph V p f g := by
  obtain ⟨R,z⟩ := V.relate D U (push f (V.env p))
    (fun s => ∃ r, V.atPair (s 2) (s 0) r ∧ V.atPair (s 3) r (s 1)) (by int16410)
  change V.Rel D U R (fun x y => ∃ r, V.atPair f x r ∧ V.atPair p r y) at z
  obtain ⟨g,v,w⟩ := select z (fun _ a =>
    let b := m.2 _ a
    let c := d.2 _ b.1
    ⟨_,c.1,_,b.2,c.2⟩)
  refine ⟨g,v,fun i y => ⟨?_,?_⟩⟩
  · intro k
    rw [← map_at v k]
    exact w _ (pair_domain v k).1
  rintro ⟨r,l,j⟩
  have t := (pair_domain m l).1
  obtain ⟨r',l',j'⟩ := w _ t
  have eq := (map_at m l').symm.trans (map_at m l)
  subst r'
  rw [← map_at d j,map_at d j']
  exact (v.2 _ t).2


end IU13B2.Dyadic.InternalTree.Loom
