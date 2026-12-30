import B2StretchImage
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

theorem column_product (h : Inaccessible V δ) (v : levels V δ W)
    (a : V.mem A (V.app W δ)) (b : V.mem B (V.app W δ)) (p : V.Product A B P) :
    V.mem P (V.app W δ) := by
  let t := V.sUnion (V.pair A B)
  have l : V.mem t (V.app W δ) := rank_union_mem h v (rank_pair_mem h v a b)
  apply rank_subset_mem v (rank_power_mem h v (rank_power_mem h v l))
  intro x e
  obtain ⟨u,y,r,s,rfl⟩ := (p _).mp e
  have ut : V.mem u t := (union_iff V A B u).mpr (.inl r)
  have yt : V.mem y t := (union_iff V A B y).mpr (.inr s)
  apply (V.laws.power_spec _ _).mpr
  intro z f
  apply (V.laws.power_spec _ _).mpr
  rcases (V.laws.pair_spec _ _ _).mp f with rfl|rfl
  · intro z g
    rcases (V.laws.pair_spec _ _ _).mp g with rfl|rfl <;> exact ut
  intro z g
  rcases (V.laws.pair_spec _ _ _).mp g with rfl|rfl
  · exact ut
  exact yt

theorem column_map (p : V.Product X Y P) (m : V.Map f X Y) :
    V.mem f (V.power P) := by
  apply (V.laws.power_spec _ _).mpr
  intro z v
  obtain ⟨i,g,rfl⟩ := m.1 _ v
  exact (product_entry p _ _).mpr ⟨g,(m.2 _ g).1⟩

theorem column_codes (G : SharpEMDecoder V) (h : Inaccessible V δ) (v : levels V δ W) :
    V.mem G.C (V.app W δ) := by
  have a := rank_omega_mem h v
  have b := column_product h v a a G.literal.1
  obtain ⟨U,u⟩ := V.cartesian V.omega (V.power G.P)
  have r := rank_power_mem h v (column_product h v a (rank_power_mem h v b) u)
  obtain ⟨K,k⟩ := V.cartesian (V.power U) (V.power G.P)
  have m := column_product h v r (rank_power_mem h v b) k
  obtain ⟨L,l⟩ := V.cartesian K V.omega
  apply rank_subset_mem v (column_product h v m a l)
  intro c w
  obtain ⟨_,_,_,y,z,p,rfl,_⟩ := (G.literal.2.1 _).mp w
  exact (product_entry l _ _).mpr ⟨(product_entry k _ _).mpr
    ⟨column_map u y,column_map G.literal.1 z⟩,p⟩

theorem column_level (v : levels V δ W) (a : V.mem β δ) :
    V.mem (V.app W β) (V.app W δ) :=
  (v.2 _ (at_top _ _) _).mpr ⟨β,a,fun _ p => p⟩

end IU13B2.Dyadic.InternalTree.Loom
