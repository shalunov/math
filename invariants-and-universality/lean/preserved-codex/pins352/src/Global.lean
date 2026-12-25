import Virtual
open Set Filter Function Cardinal
open scoped Classical
namespace Pins
universe u x
variable {X : Type x} [MeasurableSpace X] {F : Setoid X}

/-- One positive rectangle decides the product test for stable classes. -/
theorem virtual_global (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (a b : Virtual.{u,x} F) (p : a.P) (q : b.P)
    (h : ∀ᶠ z in gen (a.P × b.P), z.Thru (p,q) → F.r (a.t z.fst) (b.t z.snd)) :
    Eqv F a.t b.t := by
  have h1 : Tendsto (fun z : Path ((a.P × b.P) × (a.P × b.P)) =>
      z.fst.fst.pair z.snd.fst) (gen _) (gen _) :=
    @gen_project ((a.P × b.P) × (a.P × b.P)) (a.P × a.P) inferInstance inferInstance (fun z : (a.P × b.P) × (a.P × b.P) => (z.1.1,z.2.1))
      (fun _ _ h => ⟨h.1.1,h.2.1⟩)
      (fun z r hr => ⟨((r.1,z.1.2),(r.2,z.2.2)),⟨⟨hr.1,le_rfl⟩,⟨hr.2,le_rfl⟩⟩,rfl⟩)
      _ (fun _ _ => rfl)
  have h2 : Tendsto (fun z : Path ((a.P × b.P) × (a.P × b.P)) =>
      z.fst.snd.pair z.snd.snd) (gen _) (gen _) :=
    @gen_project ((a.P × b.P) × (a.P × b.P)) (b.P × b.P) inferInstance inferInstance (fun z : (a.P × b.P) × (a.P × b.P) => (z.1.2,z.2.2))
      (fun _ _ h => ⟨h.1.2,h.2.2⟩)
      (fun z r hr => ⟨((z.1.1,r.1),(z.2.1,r.2)),⟨⟨le_rfl,hr.1⟩,⟨le_rfl,hr.2⟩⟩,rfl⟩)
      _ (fun _ _ => rfl)
  refine Nice.force ((a.name.prod b.name) _ mF) ?_
  intro r g hg
  obtain ⟨z,hz,hg',he,ha,hb⟩ := gen_exists (r,(p,q))
    ((gen_fst.eventually hg).and ((gen_snd.eventually h).and
      ((h1.eventually a.stable).and (h2.eventually b.stable))))
  exact ⟨z.fst,hz.left,hg',F.trans ha (F.trans (he hz.right) (F.symm hb))⟩

theorem virtual_disjoint (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    {a b : Virtual.{u,x} F} (hne : ¬ Eqv F a.t b.t) :
    ∀ᶠ z in gen (a.P × b.P), ¬ F.r (a.t z.fst) (b.t z.snd) := by
  obtain ⟨s,ls,hs⟩ := (a.name.prod b.name) _ mF
  filter_upwards [hs] with z hz h
  obtain ⟨i,hi⟩ := hz.mp h
  apply hne
  refine virtual_global mF a b (z.val i).1 (z.val i).2 ?_
  filter_upwards [hs] with w hw hit
  obtain ⟨j,hj⟩ := hit
  exact hw.mpr ⟨j,ls hj hi⟩

end Pins
#print axioms Pins.virtual_global
#print axioms Pins.virtual_disjoint
