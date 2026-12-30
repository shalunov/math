import B2TableCover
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

structure typeStage (V : ZFCModel.{0}) (δ W H ρ κ A T : V.obj) : Prop where
  small : V.mem A (V.app W δ)
  trans : V.isTrans A
  crit : V.mem κ A
  typeMem : V.mem T A
  column : typeColumn V H κ T
  addresses : ∃ r D, V.mem r A ∧ V.mem (V.succ κ) A ∧ V.mem D A ∧
    V.Map r (V.succ κ) D ∧ typeColumn V ρ κ r

theorem column_hull (h : Inaccessible V δ) (v : levels V δ W) (m : V.mem x (V.app W δ)) :
    ∃ A, V.mem A (V.app W δ) ∧ V.isTrans A ∧ V.sub x A := by
  obtain ⟨β,b,y⟩ := (v.2 _ (at_top _ _) _).mp m
  exact ⟨_,column_level v b,v.trans h.1.1 (below_top b),y⟩

theorem typeStage.make (h : Inaccessible V δ) (v : levels V δ W) (k : V.mem κ δ)
    (m : V.Map ρ δ (V.app W δ)) (t : typeColumn V H κ T) (b : V.mem T (V.app W δ)) :
    ∃ A, typeStage V δ W H ρ κ A T := by
  have s := inaccessible_no_last_rank h _ k
  have u := v.ordinals h.1.1 (at_top _ _) _ s
  obtain ⟨r,a,p⟩ := restrict_map m (h.1.1.1 _ s)
  obtain ⟨D,e,f⟩ := rank_image_closed h v u a
  have q : V.Map r (V.succ κ) D :=
    ⟨a.1,fun i x => ⟨(f _).mpr ⟨i,x,(a.2 _ x).2⟩,(a.2 _ x).2⟩⟩
  have z := rank_map_mem h v u e q
  obtain ⟨A,l,w,d⟩ := column_hull h v
    (rank_pair_mem h v (rank_pair_mem h v u b) (rank_pair_mem h v z e))
  have p₀ := w _ (d _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl)))
  have p₁ := w _ (d _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl)))
  have ka := p₀ _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  refine ⟨A,l,w,w _ ka _ (at_top _ _),p₀ _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl)),
    t,r,D,p₁ _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl)),ka,
    p₁ _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl)),q,p,?_⟩
  intro i x
  refine ⟨fun y => ⟨(V.mem_succ _ _).mp (pair_domain a y).1,p _ y⟩,?_⟩
  rintro ⟨y,g⟩
  have eq := (a.2 _ ((V.mem_succ _ _).mpr y)).2
  have r' : V.atPair ρ i (V.app r i) := p _ eq
  rw [← (map_at m r').symm.trans (map_at m g)]
  exact eq

end IU13B2.Dyadic.InternalTree.Loom
