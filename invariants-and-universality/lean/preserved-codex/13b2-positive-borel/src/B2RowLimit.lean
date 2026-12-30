import B2CriticalLimit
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

variable {C EL ER ML MR Fl Fr Bdy o : V.obj}

structure rowLimit (V : ZFCModel.{0}) (κ W : V.obj) : Prop where
  ord : V.Ordinal κ
  levelsOk : levels V κ W
  infinite : V.mem V.omega κ
  next : ∀ i, V.mem i κ → V.mem (V.succ i) κ

theorem rowLimit.ofNotLast (o : V.Ordinal κ) (v : levels V κ W)
    (inf : V.mem V.omega κ) (lim : ¬ ∃ i, V.mem i κ ∧ κ = V.succ i) :
    rowLimit V κ W := by
  refine ⟨o,v,inf,?_⟩
  intro i m
  apply (ord_compare (ordinal_succ_native (ord_mem o m)) o).resolve_left
  intro s
  apply lim
  refine ⟨i,m,V.laws.ext _ _ (fun x => ⟨s x,?_⟩)⟩
  exact fun h => ((V.mem_succ _ _).mp h).elim (o.1 _ m _) (fun e => e.symm ▸ m)

theorem rowLimit.card (c : V.Card κ) (v : levels V κ W) (inf : V.mem V.omega κ) :
    rowLimit V κ W := by
  apply rowLimit.ofNotLast c.1 v inf
  rintro ⟨i,_,rfl⟩
  apply rowCard.notSucc _ c
  rcases (V.mem_succ _ _).mp inf with h|h
  · exact (ord_mem c.1 (at_top _ _)).1 _ h
  exact h ▸ (show V.sub V.omega V.omega from fun _ p => p)

theorem rowLimit.product (v : rowLimit V κ W) (l : V.mem A (V.app W κ))
    (r : V.mem B (V.app W κ)) (p : V.Product A B P) : V.mem P (V.app W κ) := by
  have z := rank_limit_closed_ordered v.levelsOk v.ord v.next l r
  have tr := v.levelsOk.trans v.ord (at_top _ _)
  have u := tr _ z _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  have hu : V.mem (V.sUnion (V.pair A B)) (V.app W κ) := by
    obtain ⟨i,t,q⟩ := (v.levelsOk.2 _ (at_top _ _) _).mp u
    apply (v.levelsOk.2 _ (at_top _ _) _).mpr
    refine ⟨i,t,?_⟩
    intro x m
    obtain ⟨b,bm,bx⟩ := (V.laws.union_spec _ _).mp m
    exact v.levelsOk.trans v.ord (below_top t) _ (q _ bm) _ bx
  have pow {a} := @rank_limit_power_closed V κ W a v.levelsOk v.ord v.next
  apply rank_subset_mem v.levelsOk (pow (pow hu))
  intro x e
  obtain ⟨i,j,a,b,rfl⟩ := (p _).mp e
  have y := (union_iff V A B i).mpr (.inl a)
  have w := (union_iff V A B j).mpr (.inr b)
  apply (V.laws.power_spec _ _).mpr
  intro t h
  apply (V.laws.power_spec _ _).mpr
  rcases (V.laws.pair_spec _ _ _).mp h with rfl|rfl
  · exact fun _ m => ((V.laws.pair_spec _ _ _).mp m).elim (fun e => e.symm ▸ y) (fun e => e.symm ▸ y)
  exact fun _ m => ((V.laws.pair_spec _ _ _).mp m).elim (fun e => e.symm ▸ y) (fun e => e.symm ▸ w)


end IU13B2.Dyadic.InternalTree.Loom
