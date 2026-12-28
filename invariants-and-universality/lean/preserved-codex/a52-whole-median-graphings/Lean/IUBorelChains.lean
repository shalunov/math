import GH.MeasColor
import GH.Projection

/- Universe-polymorphic form of preserved-codex/a11/src/IUGHLF.lean, retaining its proof. -/

/-! Borel balls and chain closures in a locally finite Borel graph. -/
namespace IUMedian.LF
open GH
variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  {G : SimpleGraph X} [G.LocallyFinite]
  (adj : MeasurableSet {p : X × X | G.Adj p.1 p.2})
include adj

private theorem finiteNear (n : ℕ) :
    MeasurableSet {p : X × X | Near G n p.1 p.2} := by
  induction n with
  | zero => simpa [Near] using
      (measurableSet_eq_fun (measurable_fst (α := X) (β := X)) measurable_snd)
  | succ n ih =>
    simp only [near_succ, Set.ofPred_or]
    refine (measurableSet_eq_fun measurable_fst measurable_snd).union
      (finite_proj (fun (p : X × X) u => G.Adj p.1 u ∧ Near G n u p.2) ?_
        (fun p => (Set.toFinite (G.neighborSet p.1)).subset fun _ h => h.1))
    exact (adj.preimage (measurable_fst.fst.prodMk measurable_snd)).inter
      (ih.preimage (measurable_snd.prodMk measurable_fst.snd))

theorem quantLF : Quant G := by
  intro Y _ _ v hv P hp
  have m (n) := finite_proj (fun y w => Near G n (v y) w ∧ P y w)
    (((finiteNear adj n).preimage ((hv.comp measurable_fst).prodMk measurable_snd)).inter hp)
    (fun y => (ball_fin G n (v y)).subset fun _ h => h.1)
  refine (MeasurableSet.iUnion m).congr (Set.ext fun y => ?_)
  simp only [Set.mem_iUnion,Set.mem_ofPred_eq]
  exact ⟨fun ⟨_,w,h,k⟩ => ⟨w,near_reach h,k⟩,
    fun ⟨w,h,k⟩ => ⟨_,w,h.coe_dist_eq_edist.symm.le,k⟩⟩

theorem measF (r : ℕ) {S : Set X} (ms : MeasurableSet S) :
    MeasurableSet {p : X × X | F G r S p.1 p.2} := by
  have m (n) : MeasurableSet {p : X × X | p.1 ∈ spread G r S {p.2} n} := by
    induction n with
    | zero =>
      exact (ms.preimage measurable_fst).inter (measurableSet_eq_fun measurable_fst measurable_snd)
    | succ n ih =>
      refine (ms.preimage measurable_fst).inter
        (Quant.ex (quantLF adj) measurable_fst
          (P := fun (p : X × X) u => u ∈ spread G r S {p.2} n ∧ Near G r p.1 u)
          (fun _ _ h => near_reach h.2) ?_)
      exact (ih.preimage (measurable_snd.prodMk measurable_fst.snd)).inter
        ((finiteNear adj r).preimage (measurable_fst.fst.prodMk measurable_snd))
  refine (MeasurableSet.iUnion m).congr (Set.ext fun p => ?_)
  simp only [Set.mem_iUnion,Set.mem_ofPred_eq,spread_iff,Set.mem_singleton_iff,exists_eq_left]

theorem measThick (r : ℕ) {S : Set X} (ms : MeasurableSet S) :
    MeasurableSet (thick G r S) :=
  Quant.ex (quantLF adj) measurable_id (P := fun x y => y ∈ S ∧ Near G r x y)
    (fun _ _ h => near_reach h.2) ((ms.preimage measurable_snd).inter (finiteNear adj r))

end IUMedian.LF
