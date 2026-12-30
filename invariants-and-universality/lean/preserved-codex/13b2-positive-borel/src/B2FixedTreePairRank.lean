import B2FixedTreePairMove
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

def fixedPool (V : ZFCModel.{0}) (f g : V.obj) :=
  V.power (V.sUnion (V.pair (V.sUnion (V.sUnion f)) (V.sUnion (V.sUnion g))))

theorem fixedRightBound (w : V.atPair f x y) :
    V.mem y (V.sUnion (V.sUnion f)) := by
  exact (V.laws.union_spec _ _).mpr ⟨_,(V.laws.union_spec _ _).mpr
    ⟨_,w,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩

theorem fixedBundle.bound {g r s t : V.obj} (h : fixedBundle V K f g r s t y) :
    V.mem y (fixedPool V f g) := by
  obtain ⟨_,_,_,_,u,_,_,_,_,w,rfl⟩ := h
  apply (V.laws.power_spec _ _).mpr
  intro x a
  apply (V.laws.union_spec _ _).mpr
  rcases (V.laws.pair_spec _ _ _).mp a with rfl|rfl
  · exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),fixedRightBound u⟩
  exact ⟨_,(V.laws.pair_spec _ _ _).mpr (.inr rfl),fixedRightBound w⟩

theorem fixedPairs.rank (h : Inaccessible V η) (v : levels V η H) :
    fixedPairs V (V.app H η) := by
  intro K k f a g ag r _ s _
  have l := rank_power_mem h v (rank_union_mem h v (rank_pair_mem h v
    (rank_union_mem h v (rank_union_mem h v a)) (rank_union_mem h v (rank_union_mem h v ag))))
  let B := V.adjoin (fixedPool V f g) V.empty
  have x := v.trans h.1.1 (at_top _ _)
  have b : V.mem B (V.app H η) := (chartBase.rank h v).insert.value x l
    (x _ (rank_omega_mem h v) _ V.laws.infinity.1.1)
  obtain ⟨D,t⟩ := V.relate K B (push K (push f (push g (push r (V.env s)))))
    (fun u => ∀ z, fixedBundle V (u 2) (u 3) (u 4) (u 5) (u 6) (u 0) z →
      fixedBundle V (u 2) (u 3) (u 4) (u 5) (u 6) (u 0) (u 1))
    (by unfold fixedBundle fixedProjection; sets16410)
  change V.Rel K B D (fun i y => ∀ z, fixedBundle V K f g r s i z →
    fixedBundle V K f g r s i y) at t
  obtain ⟨p,m,u⟩ := select t (by
    intro i _
    by_cases r' : ∃ y, fixedBundle V K f g r s i y
    · obtain ⟨y,w⟩ := r'
      exact ⟨y,(V.adjoin_iff _ _ _).mpr (.inl w.bound),fun _ _ => w⟩
    exact ⟨V.empty,(V.adjoin_iff _ _ _).mpr (.inr rfl),fun _ w => (r' ⟨_,w⟩).elim⟩)
  refine ⟨B,b,p,rank_map_mem h v k b m,m,?_⟩
  intro i y p' z _ w
  rw [← map_at m p']
  exact u _ (pair_domain m p').1 _ w

theorem fixedBundle.read {g r s t : V.obj}
    (h : fixedBundle V K f g r s t y)
    (p : fixedPure V K) (a : V.mem i K) (b : V.mem k K)
    (u : fixedProjection V r t i) (v : fixedProjection V s t k)
    (m : V.Map f D A) (n : V.Map g B A) :
    y = V.pair (V.app f i) (V.app g k) := by
  obtain ⟨i',i₁,r₁,x,g₁,k',k₁,s₁,z,g₂,u'⟩ := h
  rw [u.unique r₁ p a i₁,v.unique s₁ p b k₁,map_at m g₁,map_at n g₂]
  exact u'

end IU13B2.Dyadic.InternalTree.Loom
