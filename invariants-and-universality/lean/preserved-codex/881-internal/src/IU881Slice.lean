import IU881Rigidity
/-! Specialize an alleged counterexample to a fixed leading base.
The event is a set of *pairs of model reals*, and a frozen output is a
total internal map on all degrees. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000


def tapes (M : Model.{u}) := M.power M.omega
def twoTapes (M : Model.{u}) := cross M (tapes M) (tapes M)

def conflictTest (M : Model.{u}) (I a f g : M.obj) (x : Real M) :=
  cut M (twoTapes M) fun p =>
    let d := degree (join x (view M (first M p)))
    conflict M g d (output M I a f d (view M (second M p)))

theorem mem_conflictTest (I a f g : M.obj) (x : Real M) (p : M.obj) :
    M.mem p (conflictTest M I a f g x) ↔ M.mem p (twoTapes M) ∧
      conflict M g (degree (join x (view M (first M p))))
        (output M I a f (degree (join x (view M (first M p)))) (view M (second M p))) := by
  apply mem_cut
  have d := V.degree (joinV (RV.const x) (RV.view (firstV (V.root M))))
  exact conflictD g d ((V.const _).rd (d.ord (vectorV _ _ (RV.view (secondV (V.root M))))))

theorem conflict_iff (I a f g : M.obj) (x r z : Real M) :
    M.mem (M.ordered r.v z.v) (conflictTest M I a f g x) ↔
      conflict M g (degree (join x r)) (output M I a f (degree (join x r)) z) := by
  have u : M.mem (M.ordered r.v z.v) (twoTapes M) :=
    in_cross ((M.power_spec _ _).mpr r.sub) ((M.power_spec _ _).mpr z.sub)
  rw [mem_conflictTest,and_iff_right u,fst_pair,snd_pair,view_eq,view_eq]

def freeze (M : Model.{u}) (I a f : M.obj) (z : Real M) :=
  graphOn M (degrees M) fun t => output M I a f t z

theorem freeze_maps {I f : M.obj} (hf : Maps M (source M I) (degrees M) f)
    (a : M.obj) (z : Real M) : Maps M (degrees M) (degrees M) (freeze M I a f z) :=
  maps_graph (by unfold output; fo) fun _ ht =>
    hf.2 _ (in_cross ht (vector_in _ _ _))

theorem freeze_read (I a f : M.obj) (z : Real M) (r : Real M) :
    read M (freeze M I a f z) (degree r) = output M I a f (degree r) z :=
  rd_graph (g:=fun t => output M I a f t z) (by unfold output; fo) (in_degrees r)

/-- Two concrete tests for the remaining internal regularity work.
Neither is an input to any theorem in this file. -/
def BadSections (M : Model.{u}) :=
  ∃ A, M.sub A (twoTapes M) ∧
    (∀ r : Real M, Fair M fun z => M.mem (M.ordered r.v z.v) A) ∧
    ∀ z : Real M, ¬ Fair M (fun r => M.mem (M.ordered r.v z.v) A)

def BadSlice (M : Model.{u}) :=
  ∃ (k g : M.obj) (x : Real M),
    Maps M (degrees M) (degrees M) k ∧ Maps M (degrees M) (degrees M) g ∧
    (Fair M fun r => conflict M g (degree (join x r)) (read M k (degree (join x r)))) ∧
    ∀ t, ¬ Fair M (fun r => read M k (degree (join x r)) = t)

theorem bad_slice_of_vertical (proper : ¬ Fair M (fun _ => False))
    {I a f g : M.obj} {x z : Real M}
    (hf : Maps M (source M I) (degrees M) f)
    (hg : Maps M (degrees M) (degrees M) g)
    (u : Fair M fun r => M.mem (M.ordered r.v z.v) (conflictTest M I a f g x)) :
    BadSlice M := by
  have v : Fair M fun r => conflict M g (degree (join x r))
      (read M (freeze M I a f z) (degree (join x r))) := by
    apply u.mono
    intro r h
    rw [freeze_read]
    exact (conflict_iff _ _ _ _ _ _ _).mp h
  refine ⟨_,g,x,freeze_maps hf a z,hg,v,fun t ht => ?_⟩
  apply proper
  apply ((v.inter ht).inter (avoid_lower (read M g t))).mono
  intro r h
  obtain ⟨⟨⟨_,high⟩,eq⟩,low⟩ := h
  rw [eq] at high
  exact low (below_trans ((below_deg _ _).mpr (join_r _ _)) high)

theorem rigidity_failure (ad : AD M) {I a : M.obj} (bad : ¬ rigidity M I a) :
    BadSections M ∨ BadSlice M := by
  unfold rigidity at bad
  obtain ⟨U,u,le,ge,ne⟩ := Classical.not_forall.mp bad |>.imp fun _ p =>
    let h := Classical.not_imp.mp p
    let l := Classical.not_imp.mp h.2
    let j := Classical.not_imp.mp l.2
    And.intro h.1 (And.intro l.1 j)
  have proper := no_false_from_U u ge
  obtain ⟨g,hg,lg⟩ := le
  obtain ⟨f,hf,lf⟩ := ge
  obtain ⟨x,hx⟩ := conflict_cone ad u ne hf lf hg lg
  let A := conflictTest M I a f g x
  have hor (r : Real M) : Fair M (fun z => M.mem (M.ordered r.v z.v) A) :=
    (hx _ (join_l x r)).mono fun _ h => (conflict_iff _ _ _ _ _ _ _).mpr h
  by_cases e : ∃ z : Real M, Fair M fun r => M.mem (M.ordered r.v z.v) A
  · obtain ⟨z,hz⟩ := e
    exact .inr (bad_slice_of_vertical proper hf hg hz)
  · exact .inl ⟨A,fun _ hp => ((mem_conflictTest _ _ _ _ _ _).mp hp).1,hor,
      fun z hz => e ⟨z,hz⟩⟩
end IU881
