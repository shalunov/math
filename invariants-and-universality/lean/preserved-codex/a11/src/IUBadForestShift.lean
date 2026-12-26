import IUBadForestBase
import GH.Profile

/-! The shift graph on labelled homomorphisms from the 3-regular tree.
An unreduced word gives the same value after deletion of two consecutive
identical letters. Re-rooting at an adjacent vertex prepends a letter. -/
namespace IUA11.Shift
open Set Game SimpleGraph
open scoped Classical
noncomputable section

abbrev Word := List I
def ok : Set (Word → X) :=
  {f | (∀ w i, Along i (f w) (f (w ++ [i]))) ∧
    ∀ (a : Word) i (b : Word), f (a ++ i :: i :: b) = f (a ++ b)}

theorem ok_meas : MeasurableSet ok := by
  have edge (w : Word) (i : I) :
      MeasurableSet {f : Word → X | Along i (f w) (f (w ++ [i]))} := by
    unfold Along
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun n => ((ready_meas i n).preimage (measurable_pi_apply w)).inter
      (measurableSet_eq_fun ((toggle_cont n).measurable.comp (measurable_pi_apply w))
        (measurable_pi_apply _))
  unfold ok
  simp only [ofPred_and,ofPred_forall]
  exact (MeasurableSet.iInter fun w => MeasurableSet.iInter (edge w)).inter
    (MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _))

abbrev Vertex := ↥ok
instance : StandardBorelSpace Vertex := ok_meas.standardBorel

def shift (i : I) (f : Vertex) : Vertex :=
  ⟨fun w => f.val (i :: w), fun w j => f.property.1 (i :: w) j,
    fun a j b => f.property.2 (i :: a) j b⟩

@[simp] theorem shift_twice (i : I) (f : Vertex) : shift i (shift i f) = f :=
  Subtype.ext (funext fun w => f.property.2 [] i w)

theorem shift_meas (i : I) : Measurable (shift i) :=
  Measurable.subtype_mk (f := fun f : Vertex => fun w => f.val (i :: w)) (Measurable.of_eval fun w =>
    (measurable_pi_apply (i :: w)).comp measurable_subtype_coe)

def root (f : Vertex) := f.val []
theorem root_meas : Measurable root :=
  (measurable_pi_apply []).comp measurable_subtype_coe

theorem along_shift (i : I) (f : Vertex) : Along i (root f) (root (shift i f)) :=
  f.property.1 [] i

def graph : SimpleGraph Vertex where
  Adj f g := ∃ i, shift i f = g
  symm := by constructor; rintro f g ⟨i,rfl⟩; exact ⟨i,shift_twice i _⟩
  loopless := by constructor; rintro f ⟨i,h⟩; exact (along_shift i f).ne (congrArg root h.symm)

theorem measurable_adj : MeasurableSet {p : Vertex × Vertex | graph.Adj p.1 p.2} := by
  change MeasurableSet {p : Vertex × Vertex | ∃ i, shift i p.1 = p.2}
  rw [ofPred_exists]
  exact MeasurableSet.iUnion fun i => measurableSet_eq_fun ((shift_meas i).comp measurable_fst)
    measurable_snd

theorem local_inj {f g h : Vertex} (e : graph.Adj f g) (d : graph.Adj f h)
    (eq : root g = root h) : g = h := by
  obtain ⟨i,rfl⟩ := e
  obtain ⟨j,rfl⟩ := d
  have he : i = j := (along_shift i f).unique (eq.symm ▸ along_shift j f)
  rw [he]

def neighbors (f : Vertex) : I ≃ graph.neighborSet f := by
  refine Equiv.ofBijective (fun i => ⟨shift i f,i,rfl⟩) ⟨?_,?_⟩
  · intro i j he
    have e : shift i f = shift j f := congrArg Subtype.val he
    exact (along_shift i f).unique (e.symm ▸ along_shift j f)
  · rintro ⟨g,⟨i,rfl⟩⟩
    exact ⟨i,rfl⟩

instance : graph.LocallyFinite := fun f => Fintype.ofEquiv I (neighbors f)

theorem regular : graph.IsRegularOfDegree 3 := by
  intro f
  rw [← card_neighborSet_eq_degree,← Fintype.card_congr (neighbors f)]
  exact Fintype.card_fin _

theorem degree_bound (f : Vertex) : (graph.neighborSet f).ncard ≤ 3 := by
  rw [ncard_neighborSet,regular f]

def projection : graph →g H :=
  ⟨root,by rintro f g ⟨i,rfl⟩; exact ⟨i,along_shift i f⟩⟩

theorem project_trail {f g : Vertex} (p : graph.Walk f g) (ht : p.IsTrail) :
    (p.map projection).IsPath := by
  apply (H_acyclic.isPath_iff_isChain _).mpr
  induction p with
  | nil => simp
  | @cons f g h e q ih =>
    rw [Walk.map_cons,Walk.edges_cons,List.isChain_cons]
    refine ⟨?_,ih ht.of_cons⟩
    cases q with
    | nil => simp
    | @cons _ k _ d r =>
      rw [Walk.map_cons,Walk.edges_cons,List.head?_cons]
      intro _ hk
      obtain rfl := Option.mem_some_iff.mp hk
      intro he
      have eq : root f = root k := by
        rcases Sym2.eq_iff.mp he with ⟨a,b⟩ | ⟨a,_⟩
        · exact a.trans b
        exact a
      have ef := local_inj e.symm d eq
      have hn := (Walk.isTrail_def _).mp ht
      rw [Walk.edges_cons,Walk.edges_cons,List.nodup_cons] at hn
      exact hn.1 (List.mem_cons.mpr (.inl (by subst k; exact Sym2.eq_swap)))

theorem nil_of_root {f g : Vertex} (p : graph.Walk f g) (ht : p.IsTrail) (he : root f = root g) :
    p.Nil := by
  have h := (Walk.isPath_def _).mp (project_trail p ht)
  cases p with
  | nil => exact Walk.Nil.nil
  | cons e q =>
    rw [Walk.map_cons,Walk.support_cons,List.nodup_cons] at h
    exact (h.1 (by rw [show projection f = projection g from he]; exact (q.map projection).end_mem_support)).elim

theorem acyclic : graph.IsAcyclic :=
  fun _ p hp => hp.not_nil (nil_of_root p hp.isTrail rfl)

theorem root_inj {f g : Vertex} (r : graph.Reachable f g) (he : root f = root g) : f = g := by
  obtain ⟨p,hp⟩ := r.exists_isPath
  exact (nil_of_root p hp.isTrail he).eq

end
end IUA11.Shift
