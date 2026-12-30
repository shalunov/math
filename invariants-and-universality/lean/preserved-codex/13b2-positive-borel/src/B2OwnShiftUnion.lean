import B2OwnShiftEquality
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


def wordSupport (V : ZFCModel.{0}) (κ X : V.obj) := V.sub X κ ∧ FiniteSet V X

theorem wordSupport.count (r : wordSupport V κ X) : V.AtMost X V.omega := by
  obtain ⟨n,a,g,m,i,_⟩ := r.2
  exact V.trans (show V.AtMost X n from ⟨g,m,i⟩) (sub_bound (V.omega_ord.1 _ a))

theorem wordSupport.merge (p : wordSupport V κ X) (q : wordSupport V κ Y) :
    ∃ T, wordSupport V κ T ∧ V.sub X T ∧ V.sub Y T ∧ ∀ x, V.mem x T → V.mem x X ∨ V.mem x Y := by
  have u (x) (h : V.mem x (V.sUnion (V.pair X Y))) : V.mem x X ∨ V.mem x Y := by
    obtain ⟨z,m,v⟩ := (V.laws.union_spec _ _).mp h
    rcases (V.laws.pair_spec _ _ _).mp m with rfl|rfl
    · exact .inl v
    exact .inr v
  exact ⟨_,⟨fun x v => (u _ v).elim (p.1 x) (q.1 x),finite_union p.2 q.2⟩,
    fun _ a => (V.laws.union_spec _ _).mpr ⟨X,(V.laws.pair_spec _ _ _).mpr (.inl rfl),a⟩,
    fun _ a => (V.laws.union_spec _ _).mpr ⟨Y,(V.laws.pair_spec _ _ _).mpr (.inr rfl),a⟩,u⟩

theorem wordSupport.address (p : wordSupport V κ X) (o : V.Ordinal κ) :
    ∃ n z, V.mem n V.omega ∧ risingTuple V n X z ∧ V.Onto z n X := by
  obtain ⟨n,a,g,m,i,_⟩ := p.2
  exact ordinalAddresses o p.1 ⟨g,m,i⟩ a

theorem wordCovered.larger (p : wordCovered V Z x X) (u : V.sub X Y) : wordCovered V Z x Y :=
  fun _ a _ _ b => u _ (p _ a _ _ b)

theorem wordSystem.support (r : wordSystem V κ J W U N Z F) (u : V.mem x U) :
    ∃ X, wordSupport V κ X ∧ wordCovered V Z x X ∧
      ∀ Y, wordCovered V Z x Y → V.sub X Y := by
  have v := r.valid _ u
  have n := (r.widths.2 _ u).1
  obtain ⟨X,s,m,q⟩ := coloredRange v.1
  have i : V.InjOn (V.app Z x) (V.app N x) := by
    intro j k a b e
    rcases (ord_mem V.omega_ord n).2.2 _ _ a b with z|z|z
    · exact z
    · have d := v.2 j k a b z
      rw [e] at d
      exact (not_self d).elim
    have d := v.2 k j b a z
    rw [e] at d
    exact (not_self d).elim
  obtain ⟨g,d,l,t,_⟩ := V.inverse m i q
  refine ⟨X,⟨s,_,n,g,d,l,t⟩,(r.cover u).mpr ⟨m,v.2⟩,?_⟩
  intro Y p z k
  obtain ⟨a,b,rfl⟩ := q _ k
  exact (((r.cover u).mp p).1.2 _ b).1

end IU13B2.Dyadic.InternalTree.Loom
