import B2ShiftBasicFactor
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

theorem localMove.lowTables (a : localMove V δ W H κ ℓ θ R Y j A)
    (v : levels V ν L) (l : Inaccessible V ν) (gap : V.mem ℓ ν) :
    V.mem a.K (V.app L ν) ∧ V.mem a.I (V.app L ν) ∧
    V.mem a.E₁ (V.app L ν) ∧ V.mem a.E₂ (V.app L ν) := by
  have k := tuplesLow v l (l.1.1.1 _ gap _ a.issuer.kell) (fun z => (a.edge.tuples z).mp)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,o,_⟩ := actual_aligned_chosen a.issuer
    a.before a.after a.step.1 a.edge
  have c := o.seeds.coordinates
  have i := tuplesLow (K := a.I) v l gap (fun z u => ⟨_,(c.lengths.2 _ u).1,c.labels _ u⟩)
  exact ⟨k,i,rank_map_mem l v (rank_power_mem l v k) (rank_power_mem l v i) a.edge.table,
    rank_map_mem l v (rank_power_mem l v (column_product l v k k a.edge.sourcePairs))
      (rank_power_mem l v (column_product l v i i a.edge.targetPairs)) a.edge.table₂⟩

theorem rankPointFixed (v : levels V θ R) (o : V.Ordinal θ)
    (h : Inaccessible V ν) (k : V.mem ν θ)
    (el : Elementary V (V.app R θ) Y j) (ty : V.isTrans Y)
    (fixed : ∀ i, V.mem i ν → V.app j i = i) :
    ∀ x, V.mem x (V.app R ν) → V.app j x = x := by
  intro x hx
  obtain ⟨i,ii,s⟩ := (v.2 _ (below_top k) _).mp hx
  have next := inaccessible_no_last_rank h _ ii
  have r := Emb.fixed_below v o ⟨h.1,.inr h.2.1⟩ (below_top k) el ty fixed next
  exact r.2 _ ((v.2 _ (below_top (o.1 _ k _ next)) _).mpr ⟨_,at_top _ _,s⟩)

/-- The two maps need only agree below the second critical point. -/
theorem localMove.separateFix
    (w : localMove V δ W H κ' ℓ' θ' R' Y' σ (V.app W η))
    (ed : V.mem η δ) (ke : V.mem κ' η) :
    ∀ x, V.mem x (V.app W κ') → V.app w.f x = x ∧ V.app σ x = x := by
  have b := w.issuer
  have big : Inaccessible V κ' := w.issue.inaccessible
  have o := b.h.1.1
  have k := b.v.ordinals o (below_top ed) _ ke
  have long := rankPointFixed b.r b.θo big (b.θo.1 _ b.δθ _ b.kδ) b.el b.ty b.fixed
  obtain ⟨D,v⟩ := b.v.restrict o ed
  have small := b.v.agree v o (below_top ed) (at_top _ _)
  have short : Elementary V (V.app D η) w.T w.f := small ▸ w.step
  have fix := rankPointFixed v (ord_mem o ed) big ke short w.after (w.jumps k).1
  intro x hx
  refine ⟨fix _ ?_,long _ ?_⟩
  · rwa [← b.v.agree v o (below_top ed) (below_top ke)]
  · rwa [b.r.agree b.v b.θo (below_top b.δθ) (below_top b.kδ)]

end IU13B2.Dyadic.InternalTree.Loom
