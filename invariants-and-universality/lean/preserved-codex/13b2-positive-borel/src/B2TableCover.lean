import B2MarkedStretch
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

variable {μ : V.obj}

structure columnCover (V : ZFCModel.{0}) (W ρ τ μ : V.obj) : Prop where
  high : V.mem τ μ
  full : ∀ x, V.mem x (V.app W τ) → ∃ i, V.mem i μ ∧ V.atPair ρ i x ∧
    V.mem (V.ordered i x) (V.app W μ)

theorem columnCover.make (h : Inaccessible V δ) (v : levels V δ W)
    (m : V.Map ρ δ (V.app W δ)) (onto : V.Onto ρ δ (V.app W δ))
    (r : V.mem τ δ) :
    ∃ μ, V.mem μ δ ∧ columnCover V W ρ τ μ := by
  have o := h.1.1
  have s := v.mono o (at_top _ _) r
  obtain ⟨_,a⟩ := V.relate (V.app W τ) (V.app W δ) (push δ (V.env ρ))
    (fun s => ∃ i, V.mem i (s 2) ∧ V.atPair (s 3) i (s 0) ∧ s 1 = V.ordered i (s 0)) (by sets16410)
  obtain ⟨f,q,b⟩ := select a (by
    intro x c
    obtain ⟨i,l,e⟩ := onto _ (s _ c)
    have g : V.atPair ρ i x := e ▸ (m.2 _ l).2
    exact ⟨_,enum_subset h v m _ g,i,l,g,rfl⟩)
  obtain ⟨β,k,p⟩ := rank_map_bounded h v (rank_member_small h v (column_level v r)) q
  obtain ⟨μ,md,t,z⟩ : ∃ μ, V.mem μ δ ∧ V.mem τ μ ∧ V.sub (V.app W β) (V.app W μ) := by
    rcases ord_compare (ord_mem o r) (ord_mem o k) with c|c
    · have u := inaccessible_no_last_rank h _ r
      refine ⟨_,u,at_top _ _,v.mono o (below_top u) ?_⟩
      apply (V.mem_succ _ _).mpr
      rcases o.2.2 _ _ k r with e|e|e
      · exact .inr e
      · exact .inl e
      exact (not_self (c _ e)).elim
    exact ⟨β,k,c,fun _ h => h⟩
  refine ⟨μ,md,t,?_⟩
  intro x y
  obtain ⟨i,l,g,e⟩ := b x y
  have w : V.mem (V.ordered i x) (V.app W μ) := e ▸ z _ (p _ y)
  have tr := v.trans o (below_top md)
  have iw : V.mem i (V.app W μ) := tr _ (tr _ w _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))) _
    ((V.laws.pair_spec _ _ _).mpr (.inl rfl))
  exact ⟨i,ordinal_in_actual_rank o v (below_top md) (ord_mem o l) iw,g,w⟩

theorem columnCover.grow (v : levels V δ W) (o : V.Ordinal δ) (l : V.mem ℓ δ)
    (h : columnCover V W ρ τ μ) (b : V.mem μ ℓ) :
    columnCover V W ρ τ ℓ := by
  have s := (ord_mem o l).1 _ b
  refine ⟨s _ h.high,?_⟩
  intro x y
  obtain ⟨i,r,g,m⟩ := h.full _ y
  exact ⟨i,s _ r,g,v.mono o (below_top l) b _ m⟩

end IU13B2.Dyadic.InternalTree.Loom
