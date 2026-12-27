import CrossMaster
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

variable {P L T D Q R a p q x y b t u : M.obj} {G : Set M.obj}

def internalOrder (o : OrderOn M P L) : IU11121.Forcing.Order M.toSets where
  valid := fun x => M.mem x P
  below := M.atPair L
  refl := o.refl
  trans := o.transitive _ _ _

theorem presentation_exists (o : OrderOn M P L) : Nonempty (Presentation (internalOrder o)) := by
  obtain ⟨E,b⟩ := M.relate P P (M.env L) (fun s => M.atPair (s 2) (s 0) (s 1)) (by int16410)
  change M.Rel P P E (M.atPair L) at b
  refine ⟨P,E,fun _ => Iff.rfl,?_⟩
  intro x y
  constructor
  · intro h
    obtain ⟨i,j,hi,hj,k⟩ := b.1 _ h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) k
    exact ⟨hi,hj,(b.2 _ _ hi hj).mp h⟩
  exact fun h => (b.2 _ _ h.1 h.2.1).mpr h.2.2

noncomputable def graph (o : OrderOn M P L) := Classical.choice (presentation_exists o)

theorem graph_carrier (o : OrderOn M P L) : (graph o).carrier = P :=
  M.laws.ext _ _ (fun x => (graph o).valid x)

theorem meeting_iff (o : OrderOn M P L) : Generic (internalOrder o) G ↔ Meets M P L G := by
  let c := graph o
  have eq (x y) (hx : M.mem x P) (hy : M.mem y P) :
      M.atPair c.edges x y ↔ M.atPair L x y :=
    (c.edge _ _).trans ⟨fun r => r.2.2,fun h => ⟨hx,hy,h⟩⟩
  have ce : c.carrier = P := graph_carrier o
  have dense (S) : DenseOn M c.carrier c.edges S ↔ DenseOn M P L S := by
    rw [ce]
    apply and_congr_right
    intro sub
    exact forall_congr' fun p => forall_congr' fun hp =>
      exists_congr fun q => and_congr_right fun hq => eq q p (sub _ hq) hp
  constructor
  · intro g
    have m := to_meets c g
    refine ⟨g.valid,g.nonempty,fun _ _ h k r => g.weaker _ h _ ⟨g.valid _ h,k,r⟩,?_,
      fun _ d => m.meets _ ((dense _).mpr d)⟩
    intro p q hp hq
    obtain ⟨r,hr,f,t⟩ := g.directed _ hp _ hq
    exact ⟨r,hr,f.2.2,t.2.2⟩
  · intro m
    apply meets_generic c
    refine ⟨fun _ h => (c.valid _).mpr (m.inside _ h),m.inhabited,?_,?_,
      fun _ d => m.meets _ ((dense _).mp d)⟩
    · exact fun _ _ h k r => m.weak _ _ h ((c.valid _).mp k) ((c.edge _ _).mp r).2.2
    intro p q hp hq
    obtain ⟨r,hr,f,t⟩ := m.directed _ _ hp hq
    exact ⟨r,hr,(eq _ _ (m.inside _ hr) (m.inside _ hp)).mpr f,
      (eq _ _ (m.inside _ hr) (m.inside _ hq)).mpr t⟩

theorem cut_order (o : OrderOn M P L) (c : Cut M P a Q) : OrderOn M Q L :=
  ⟨fun _ h => o.refl _ ((c _).mp h).1,fun _ _ _ h k l =>
    o.transitive _ _ _ ((c _).mp h).1 ((c _).mp k).1 ((c _).mp l).1⟩

def segment (M : ZFCModel.{0}) (G : Set M.obj) (Q : M.obj) : Set M.obj :=
  { p | p ∈ G ∧ M.mem p Q }

theorem segment_generic (it : Iteration M P L T D) (ha : M.mem a M.omegaTwo)
    (c : Cut M P a Q) (g : Generic (internalOrder it.orderOn) G) :
    Generic (internalOrder (cut_order it.orderOn c)) (segment M G Q) :=
  (meeting_iff _).mpr (project it.projections ha c ((meeting_iff _).mp g))

end IU13B2.Dyadic.Cross
