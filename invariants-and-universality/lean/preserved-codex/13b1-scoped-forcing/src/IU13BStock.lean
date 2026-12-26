import IU13BInternal

/-! The stock of old assignments is the whole first forcing, with countability
witnessed by actual enumeration graphs belonging to the same ground. -/
namespace IU13B.Internal
open IUActualGroundForcing IU13B.First.Ground ZFSet
noncomputable section
variable {M : Z} {P : InternalForcing M}

theorem enum_union (B : GroundBase M) (U : SequenceFragment M)
    {a b : Z} (ha : a ∈ M) (hb : b ∈ M) (ea : Enumerated M a) (eb : Enumerated M b) :
    Enumerated M (a ∪ b) := by
  have ab := B.upair ha hb
  have rel := B.prod U.omega_mem (B.prod ab (B.singleton hb))
  obtain ⟨f,hf,h0,hm,hs⟩ := U.dc _ ab _ rel _ (mem_insert a {b})
    (fun _ hi _ hx => ⟨b,mem_pair.mpr (Or.inr rfl),
      pair_mem_prod.mpr ⟨hi,pair_mem_prod.mpr ⟨hx,mem_singleton.mpr rfl⟩⟩⟩)
  have h1 : f 1 = b := mem_singleton.mp (pair_mem_prod.mp (pair_mem_prod.mp (hs 0)).2).2
  have eq : range f = ({a,b} : Z) := by
    apply ZFSet.ext
    intro x
    constructor
    · intro h
      obtain ⟨n,rfl⟩ := mem_range.mp h
      exact hm n
    · intro h
      rcases mem_pair.mp h with rfl | rfl
      · exact mem_range.mpr ⟨0,h0⟩
      · exact mem_range.mpr ⟨1,h1⟩
  have he (n : ℕ) : Enumerated M (f n) := by
    rcases mem_pair.mp (hm n) with h | h
    · rw [h]; exact ea
    · rw [h]; exact eb
  have hu := enumerated_union U hf he
  rw [eq] at hu
  exact hu

theorem graph_join {a b : Assignment}
    (h : ∀ x y z, a.val x = some y → b.val x = some z → y = z) :
    graph (a.join b) = graph a ∪ graph b := by
  apply ZFSet.ext
  intro x
  rw [mem_union]
  constructor
  · intro hx
    obtain ⟨u,rfl⟩ := mem_range.mp hx
    have k := u.property
    change (a.val u.val.1 <|> b.val u.val.1) = some u.val.2 at k
    cases e : a.val u.val.1 with
    | none =>
      rw [e] at k
      exact Or.inr (mem_graph.mpr k)
    | some y =>
      rw [e] at k
      exact Or.inl (mem_graph.mpr (e.trans k))
  · exact fun k => k.elim (fun hx => graph_ext.mpr (a.join_left b) hx)
      (fun hx => graph_ext.mpr (Assignment.join_right h) hx)

variable (A : Assigned P) (B : ModelsGround M) (U : SequenceFragment M) (V : ModelsRead M)

include A B U V in
theorem add_input {x : C} (hx : tape x ∈ M) (a : Assignment) (ha : graph a ∈ P.carrier) :
    ∃ b : Assignment, graph b ∈ P.carrier ∧ b.Ext a ∧ b.val x ≠ none := by
  obtain ⟨q,hq,y,_,h⟩ :=
    extend_domain P A B U (read_separation P B V) ⟨_,ha⟩ hx
  obtain ⟨b,hb⟩ := ((A.carrier _).mp q.property).2.2
  refine ⟨b,hb.symm ▸ q.property,graph_ext.mp (by rw [hb]; exact (A.order _ _).mp hq),?_⟩
  rw [← hb] at h
  obtain ⟨v,hv⟩ := mem_range.mp h
  rw [← tape_inj (pair_inj.mp hv).1, v.property]
  simp

def stock (A : Assigned P) (B : ModelsGround M) (U : SequenceFragment M) (V : ModelsRead M) :
    Stock where
  A := {a | graph a ∈ P.carrier}
  merge := by
    intro a ha b hb h
    change graph a ∈ P.carrier at ha
    change graph b ∈ P.carrier at hb
    change graph (a.join b) ∈ P.carrier
    obtain ⟨hma,hea,_⟩ := (A.carrier _).mp ha
    obtain ⟨hmb,heb,_⟩ := (A.carrier _).mp hb
    have base := (B.checkFragment P).toGroundBase
    exact (A.carrier _).mpr (by
      rw [graph_join h]
      exact ⟨base.union hma hmb,enum_union base U hma hmb hea heb,_,graph_join h⟩)
  extend := by
    rintro a ha x ⟨b,hb,hx⟩
    refine add_input A B U V ?_ a ha
    cases k : b.val x with
    | none => exact (hx k).elim
    | some y => exact (old_pair P ⟨_,hb⟩ (mem_graph.mpr k)).1

/-- Projection includes all weaker first conditions. -/
def project (P : InternalForcing M) (G : Set R) : Set P.Conditions :=
  {q | ∃ p ∈ G, q.val ⊆ graph p.a}

variable {A B U V}
  {e : Stem ↪ ℕ} {hc : carrier e (stock A B U V) ∈ M}
  {ho : order e (stock A B U V) ∈ M} {G : Set (poset e P hc ho).Conditions}

theorem project_generic (H : ModelsCuts M) (hg : Generic (poset e P hc ho) G) :
    Generic P (project P (liftFilter G)) := by
  have f := generic_meets B H U.omega_mem hg
  constructor
  · obtain ⟨p,hp,_⟩ := f.long 0
    exact ⟨⟨graph p.a,f.old hp⟩,p,hp,fun _ h => h⟩
  · rintro a b ⟨p,hp,k⟩ ⟨q,hq,l⟩
    obtain ⟨t,ht,htp,htq⟩ := f.directed hp hq
    exact ⟨⟨graph t.a,f.old ht⟩, ⟨t,ht,fun _ h => h⟩,
      (A.order _ _).mpr (fun _ h => graph_ext.mpr htp.1 (k h)),
      (A.order _ _).mpr (fun _ h => graph_ext.mpr htq.1 (l h))⟩
  · rintro a b ⟨p,hp,k⟩ h
    exact ⟨p,hp,fun _ z => k ((A.order _ _).mp h z)⟩
  · intro D hD _ hd
    have dense : (stock A B U V).Dense {p | graph p.a ∈ D} := by
      intro p hp
      obtain ⟨b,hb,d⟩ := hd ⟨graph p.a,hp⟩
      obtain ⟨a,ha⟩ := ((A.carrier _).mp b.property).2.2
      have ext : a.Ext p.a := graph_ext.mp (by rw [ha]; exact (A.order _ _).mp hb)
      have ok (x : C) (hx : x ∈ p.b.H) : a.val x ≠ none := by
        rw [ext x _ (p.data hx)]
        simp
      exact ⟨⟨a,p.b,ok⟩,show graph a ∈ P.carrier from ha.symm ▸ b.property,
        ⟨ext,Second.ext_refl _ _⟩, show graph a ∈ D from ha.symm ▸ d⟩
    obtain ⟨p,hp,d⟩ := meet_cut hg ((cuts P B H).proj _ hc _ hD)
      (fun _ hp => proj_iff e P (P.down hc (in_carrier e hp)) D) dense
    exact ⟨⟨graph p.a,f.old hp⟩,⟨p,hp,fun _ k => k⟩,d⟩

theorem projected_graph (H : ModelsCuts M) (hg : Generic (poset e P hc ho) G)
    (x y : C) :
    pair (tape x) (tape y) ∈ sUnion (filterSet P (project P (liftFilter G))) ↔
      tape x ∈ M ∧ g (generic_meets B H U.omega_mem hg).stream x = y := by
  have f := generic_meets B H U.omega_mem hg
  obtain ⟨u,_⟩ := (project_generic H hg).nonempty
  rw [old_iff P A B U V u x]
  change _ ↔ (stock A B U V).Old x ∧ g f.stream x = y
  rw [← f.union_graph, mem_sUnion]
  constructor
  · rintro ⟨z,hz,k⟩
    obtain ⟨a,rfl⟩ := mem_range.mp hz
    obtain ⟨p,hp,d⟩ := a.property
    exact ⟨p,hp,mem_graph.mp (d k)⟩
  · rintro ⟨p,hp,hx⟩
    exact ⟨_,(mem_filterSet P _ ⟨graph p.a,f.old hp⟩).mpr ⟨p,hp,fun _ k => k⟩,
      mem_graph.mpr hx⟩
