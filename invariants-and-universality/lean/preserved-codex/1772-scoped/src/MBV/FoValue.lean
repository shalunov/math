import MBV.FoUpper
import MBV.FoStar

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {ρ k : Cardinal.{u}} {P : Type u} [Preorder P]
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "N" => Name B
namespace Wood
local notation "L" => ordLabel ρ.ord

/-- Even if receivers are arbitrary graphs and the metric requirement
is dropped, this one forest avoids the entire proposed family. -/
def FixedMiss (P : Type u) [Preorder P] (l : Levels ρ) : Prop :=
  ∀ J : Type u, #J ≤ ρ → ∀ Y : J → Name (PosetRO P),
    ∃ X, ForestAt l X ⊤ ∧ ∀ j (d : PosetRO P), GraphAt L d (Y j) →
      ∀ E, ValEmbeddingAt L d X (Y j) E → d = ⊥

theorem fixed_miss (hp : RegularProtection P) (hr : ρ.IsSingular)
    (fix : ℵ_ ρ.ord = ρ) (l : Levels ρ) : FixedMiss P l := by
  intro J hj Y
  choose H he using fun j => receiver_matrix (ρ := ρ) (Y j)
  obtain ⟨inj,hi,lt⟩ := fixed_palette fix
  obtain ⟨a,skip⟩ := omit_root_palettes hp hr hi inj hj H
  obtain ⟨X,cap,ac,⟨R⟩⟩ := forest_star hr l fixedDegree hi lt a
  refine ⟨X.readGraph L,read_forest cap ac,?_⟩
  intro j d hY E hE
  have read (x y : V) : d ⊓ X.bit x y =
      d ⊓ mem (pair (check (L x)) (check (L y))) (X.readGraph L) := by
    rw [BooleanSimpleGraph.readGraph,ground_graphMatrix_read L (ordLabel_inj _)]
  exact R.miss (skip j) (ValEmbeddingAt.to_map_on (ordLabel_inj _) read (he j _ hY) hE)

theorem estimates (hr : ρ.IsSingular) (l : Levels ρ) (bank : Bank P ρ (succ ρ))
    {d : B} (hd : d ≠ ⊥) :
    (1 ≤ number l d ∧ number l d ≤ succ ρ) ∧
    (FixedMiss P l → number l d = succ ρ) := by
  obtain ⟨J,hJ,hc⟩ := upper hr.aleph0_le l bank d
  let C := {k | ∃ M : Type u, #M = k ∧ Cover l M d}
  have hit : #J ∈ C := ⟨J,rfl,hc⟩
  have hi : number l d ≤ succ ρ := (csInf_le' hit).trans hJ
  have pos : ∃ p : P, condition p ≤ d := by
    by_contra hn
    exact hd (bot_unique (fun p hp => (hn ⟨p,(condition_le_iff _ _).mpr hp⟩).elim))
  obtain ⟨p,hp⟩ := pos
  refine ⟨⟨le_csInf ⟨_,hit⟩ ?_,hi⟩,fun low => hi.antisymm (le_csInf ⟨_,hit⟩ ?_)⟩
  · rintro _ ⟨M,rfl,Y,_,cov⟩
    let G : BooleanSimpleGraph B V := ⟨fun _ _ => ⊥,fun _ _ => rfl,fun _ => rfl⟩
    have cap : Capped l G := by
      apply (capped_iff l G).mpr
      intro _ q
      exact ⟨q,le_rfl,0,hr.pos,fun _ _ => ⊥,fun _ _ _ _ => disjoint_bot_left,
        fun _ => inf_le_right.trans bot_le⟩
    have ac : Acyclic G ⊤ := by
      intro T nonempty
      obtain ⟨x,hx⟩ := nonempty
      exact le_iSup_of_le (⟨x,hx⟩ : T) (by simp [G])
    obtain ⟨_,_,j,_⟩ := cov ⊤ _ (read_forest cap ac) p hp le_top
    exact Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨j⟩)
  rintro _ ⟨M,rfl,Y,hY,cov⟩
  apply le_of_not_gt
  intro small
  obtain ⟨X,hX,miss⟩ := low M (Order.lt_succ_iff.mp small) Y
  obtain ⟨q,hq,j,E,hE⟩ := cov ⊤ X hX p hp le_top
  have graph := ((hY j).shrink ((condition_mono hq).trans hp)).1
  exact (condition_le_iff q ⊥).mp (miss j _ graph E hE.1).le

#print FixedMiss
#print axioms fixed_miss
#print axioms estimates
end Wood
end MixedBV
end
