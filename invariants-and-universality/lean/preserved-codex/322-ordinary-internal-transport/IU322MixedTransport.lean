import IU322Tagged

/-! One map on internal pairs, represented by a single internal arity-two test. -/
open IU16410 IU823FO Set Function
open scoped Classical
noncomputable section
namespace IU322.Internal
universe u
variable (M : Model.{u})
set_option maxHeartbeats 1800000

theorem well_one : CE321.Well M (oneIndex M) M.empty := by
  have uniq (i j) (hi : M.mem i (oneIndex M)) (hj : M.mem j (oneIndex M)) :=
    ((mem_one M _).mp hi).trans ((mem_one M _).mp hj).symm
  exact ⟨⟨fun _ _ => M.empty_spec _,fun _ _ _ _ _ _ h => (M.empty_spec _ h).elim,
    fun i j hi hj => .inr (.inl (uniq i j hi hj))⟩,
    fun _ _ x hx => ⟨x,hx,fun _ _ => M.empty_spec _⟩⟩

theorem ce_uniform (up : CE321.OrdinalProjection M) (f : M.obj) :
    ∃ e, CE321.Copy M e ∧ injection M e (hat M) (space M) ∧
      CE321.Uniform M e f f (num M 2) (num M 2) := by
  obtain ⟨a,c,k⟩ := CE321.common_copy up (well_one M)
    (IU311Internal.unary M (num M 2)) (IU311Internal.unary M f)
  have h0 := (mem_one M _).mpr rfl
  have u := k _ _ h0 h0
  have two : (CE321.ar M (IU311Internal.unary M (num M 2)) M.empty).v = num M 2 := by
    unfold CE321.ar
    rw [(unary_spec M _).2 _ h0]
    exact congrArg N.v (asN_v (⟨_,num_mem M 2⟩ : N M))
  rw [two,(unary_spec M _).2 _ h0] at u
  obtain ⟨e,onE,v⟩ := IU311Internal.map_exists (hat M) (f:=read M a) (by fo)
  have atL (x) (h : CE321.Listed M x) : read M e x = read M a x :=
    v x ((mem_hat M _).mpr ((listed_small M _).mp h))
  have into (x) (h : CE321.Listed M x) :
      CE321.Listed M (read M e x) ∧ CE321.Endless M (read M e x) := by
    rw [atL _ h]
    exact c.maps x h
  have inj (x y) (h : CE321.Listed M x) (j : CE321.Listed M y) :
      read M e x = read M e y → x = y := by
    rw [atL _ h,atL _ j]
    exact c.injective _ _ h j
  have li (x) (hx : M.mem x (hat M)) := (listed_small M _).mpr ((mem_hat M _).mp hx)
  have act {n w} (hw : CE321.Tuple M n w) :
      CE321.liftTuple M e n w = CE321.liftTuple M a n w := by
    unfold CE321.liftTuple
    apply CE321.graph_congr _ (by fo) (by fo)
    exact fun i hi => atL _ (hw.2 i hi)
  refine ⟨e,⟨into,inj,?_,?_⟩,⟨onE,fun x hx => (mem_space M _).mpr
    (ce_large M (into x (li _ hx)).1 (into x (li _ hx)).2),
    fun x y hx hy => inj x y (li _ hx) (li _ hy)⟩,?_⟩
  · obtain ⟨l,p,q⟩ := c.borel
    exact ⟨l,fun t x h => by rw [atL x (CE321.names_listed h)]; exact p t x h,q⟩
  · intro n m w z h j
    rw [act h,act j]
    exact c.preserves n m w z h j
  · intro w z r s h j p q same
    unfold CE321.agrees CE321.ans
    rw [act h,act j,act p,act q]
    exact u _ _ _ _ h j p q same

theorem ce_preserves {e : M.obj} (c : CE321.Copy M e) (t : J → M.obj)
    (h : ∀ i, Small M (t i)) : closed M (read M e ∘ t) = closed M t := by
  have ha (i) : Small M ((read M e ∘ t) i) :=
    (listed_small M _).mp (c.maps _ ((listed_small M _).mpr (h i))).1
  apply (ce_eq M ha h).mp
  let n : N M := ⟨_,num_mem M 2⟩
  have k := c.preserves n n _ _ (tuple2 M (x:=t ∘ Sum.inl) (fun i => h (.inl i)))
    (tuple2 M (x:=t ∘ Sum.inr) (fun i => h (.inr i)))
  dsimp only [n] at k
  rw [lift_table,lift_table] at k
  exact k

def evaluations (g w : M.obj) :=
  read M g (M.pair (read M w (at2 M 0)) (read M w (at2 M 1)))

theorem evaluation_graph (g : M.obj) :
    ∃ f, ∀ x : Vec M, (∀ i, Small M (x i)) →
      read M f (table2 M x) = read M g (upair M x) := by
  let dom := M.power (CE321.prod M (num M 2) (hat M))
  obtain ⟨f,hf⟩ := graph_exists M dom (f:=evaluations M g) (by unfold evaluations; fo)
  refine ⟨f,fun x hx => ?_⟩
  have d : M.mem (table2 M x) dom := by
    apply (M.power_spec _ _).mpr
    intro z hz
    obtain ⟨i,hi,rfl⟩ := ((table2_spec M x).1 z).mp hz
    obtain ⟨j,rfl⟩ := (mem_two M i).mp hi
    rw [(table2_spec M x).2]
    exact (CE321.mem_prod _ _ _).mpr ⟨_,_,hi,(mem_hat M _).mpr (hx j),rfl⟩
  rw [graph_read M hf d,evaluations,(table2_spec M x).2,(table2_spec M x).2]
  rfl

theorem mixed_transport (up : CE321.OrdinalProjection M) (g : M.obj) :
    ∃ e, CE321.Copy M e ∧ injection M e (hat M) (space M) ∧
      ∀ x y u v, Legal M x → Legal M y → Legal M u → Legal M v →
        shapeCode M fourLabels (joint M x y) = shapeCode M fourLabels (joint M u v) →
        (answer M e g x = answer M e g y ↔ answer M e g u = answer M e g v) := by
  obtain ⟨f,hf⟩ := evaluation_graph M g
  obtain ⟨e,c,i,k⟩ := ce_uniform M up f
  refine ⟨e,c,i,?_⟩
  intro x y u v hx hy hu hv h
  have j {x y} (a : Legal M x) (b : Legal M y) : ∀ i, Small M (joint M x y i) := by
    rintro (i|i)
    · exact a.1 i
    · exact b.1 i
  have eq := (ce_eq M (j hx hy) (j hu hv)).mpr ((shape_eq M fourLabels _ _).mp h)
  have answer_eq {x} (a : Legal M x) :
      CE321.ans M e f (num M 2) (table2 M x) = answer M e g x := by
    rw [CE321.ans,lift_table]
    exact hf _ fun l => (listed_small M _).mp (c.maps _ ((listed_small M _).mpr (a.1 l))).1
  have t := k _ _ _ _ (tuple2 M hx.1) (tuple2 M hy.1) (tuple2 M hu.1) (tuple2 M hv.1) eq
  rwa [CE321.agrees,CE321.agrees,answer_eq hx,answer_eq hy,answer_eq hu,answer_eq hv] at t

end IU322.Internal
