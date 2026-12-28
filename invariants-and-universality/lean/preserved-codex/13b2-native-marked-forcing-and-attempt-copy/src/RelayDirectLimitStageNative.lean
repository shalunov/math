import RelayActualDirectLimitNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8500000

open IU16410 IU16410.ZFCModel IU13B1.Large

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

theorem actual_diagram_loop_id {L J i f : V.obj}
    (d : ActualElementaryDiagram V L J) (iw : V.mem i V.omega)
    (a : StageArrow V J i i f) :
    ∀ x, V.mem x (V.app L i) → V.app f x = x := by
  intro x xi
  have el := d.admissible _ _ _ iw iw (.inl rfl) a
  have xt := (el.1.2 _ xi).1
  have h := d.cocycle _ _ _ _ _ _ iw iw iw (.inl rfl) (.inl rfl) a a a _ xi
  exact (el.2.1 _ _ xi xt h).symm


/-- The actual quotient direct limit is extensional. A separation of
two distinct classes is taken in one genuine common receiving rank. -/
theorem actual_direct_limit_extensional
    {L J P U f μ : V.obj} (d : ActualElementaryDiagram V L J)
    (raw : ∀ p, V.mem p P ↔ RawStagePoint V L p)
    (fm : V.Map f P U) (onto : V.Onto f P U)
    (eq : ∀ i k x y, V.mem i V.omega → V.mem k V.omega →
      V.mem x (V.app L i) → V.mem y (V.app L k) →
      (V.app f (V.ordered i x) = V.app f (V.ordered k y) ↔ LimitEvent V L J true i x k y))
    (mem : ∀ i k x y, V.mem i V.omega → V.mem k V.omega →
      V.mem x (V.app L i) → V.mem y (V.app L k) →
      (V.atPair μ (V.app f (V.ordered i x)) (V.app f (V.ordered k y)) ↔ LimitEvent V L J false i x k y)) :
    ∀ u v, V.mem u U → V.mem v U → u ≠ v →
      ∃ w, V.mem w U ∧
        ((V.atPair μ w u ∧ ¬V.atPair μ w v) ∨ (V.atPair μ w v ∧ ¬V.atPair μ w u)) := by
  classical
  intro u v uU vU uv
  obtain ⟨p,pp,pu⟩ := onto _ uU
  obtain ⟨q,qp,qv⟩ := onto _ vU
  subst u v
  obtain ⟨i,x,iw,xi,rfl⟩ := (raw _).mp pp
  obtain ⟨k,y,kw,yk,rfl⟩ := (raw _).mp qp
  obtain ⟨m,mw,im,km⟩ := stages_have_join iw kw
  obtain ⟨a,aa⟩ := d.arrow _ _ iw mw im
  obtain ⟨b,bb⟩ := d.arrow _ _ kw mw km
  obtain ⟨z,zz⟩ := d.arrow _ _ mw mw (.inl rfl)
  have ax := (d.admissible _ _ _ iw mw im aa).1.2 _ xi
  have by' := (d.admissible _ _ _ kw mw km bb).1.2 _ yk
  have distinct : V.app a x ≠ V.app b y := fun e => uv ((eq _ _ _ _ iw kw xi yk).mpr
    ⟨m,(event_at_given_stage d iw kw mw im km aa bb xi yk).mpr e⟩)
  have sep : ∃ w, Separates V w (V.app a x) (V.app b y) := by
    apply Classical.byContradiction
    intro h
    apply distinct
    apply V.laws.ext
    intro w
    exact ⟨fun ax => Classical.byContradiction (fun by' => h ⟨w,.inl ⟨ax,by'⟩⟩),
      fun by' => Classical.byContradiction (fun ax => h ⟨w,.inr ⟨by',ax⟩⟩)⟩
  obtain ⟨w,s⟩ := sep
  have wm := s.elim (fun l => d.ranks _ mw _ ax.1 _ l.1) (fun r => d.ranks _ mw _ by'.1 _ r.1)
  have fixw := actual_diagram_loop_id d mw zz _ wm
  have wP := (raw _).mpr ⟨m,w,mw,wm,rfl⟩
  have l := (mem _ _ _ _ mw iw wm xi).trans
    ((limit_event_at_arbitrary_receiver d mw iw mw (.inl rfl) im wm xi).trans
      (event_at_given_stage (same := false) d mw iw mw (.inl rfl) im zz aa wm xi))
  have r := (mem _ _ _ _ mw kw wm yk).trans
    ((limit_event_at_arbitrary_receiver d mw kw mw (.inl rfl) km wm yk).trans
      (event_at_given_stage (same := false) d mw kw mw (.inl rfl) km zz bb wm yk))
  change (_ ↔ V.mem (V.app z w) (V.app a x)) at l
  change (_ ↔ V.mem (V.app z w) (V.app b y)) at r
  rw [fixw] at l r
  exact ⟨_,(fm.2 _ wP).1,s.elim
    (fun p => .inl ⟨l.mpr p.1,fun bs => p.2 (r.mp bs)⟩)
    (fun p => .inr ⟨r.mpr p.1,fun bs => p.2 (l.mp bs)⟩)⟩

/-- Actual in-model stage embedding into the direct-limit set, preserving
and reflecting the literal membership relation and preserving the real
representative evaluation. No claim of elementary limit is made here. -/
theorem actual_direct_limit_stage_embedding
    {L J P U f μ i : V.obj} (d : ActualElementaryDiagram V L J) (iw : V.mem i V.omega)
    (raw : ∀ p, V.mem p P ↔ RawStagePoint V L p)
    (fm : V.Map f P U)
    (eq : ∀ x y, V.mem x (V.app L i) → V.mem y (V.app L i) →
      (V.app f (V.ordered i x) = V.app f (V.ordered i y) ↔ LimitEvent V L J true i x i y))
    (mem : ∀ x y, V.mem x (V.app L i) → V.mem y (V.app L i) →
      (V.atPair μ (V.app f (V.ordered i x)) (V.app f (V.ordered i y)) ↔ LimitEvent V L J false i x i y)) :
    ∃ j, V.Map j (V.app L i) U ∧ V.InjOn j (V.app L i) ∧
      (∀ x, V.mem x (V.app L i) → V.app j x = V.app f (V.ordered i x)) ∧
      ∀ x y, V.mem x (V.app L i) → V.mem y (V.app L i) →
       (V.atPair μ (V.app j x) (V.app j y) ↔ V.mem x y) := by
  obtain ⟨JW,t⟩ := V.relate (V.app L i) U (push f (V.env i))
    (fun s => ∃ p, p = V.ordered (s 3) (s 0) ∧ V.atPair (s 2) p (s 1)) (by sets16410)
  change V.Rel (V.app L i) U JW (fun x y => ∃ p, p = V.ordered i x ∧ V.atPair f p y) at t
  obtain ⟨jm,row⟩ := t.map (by
    intro x xi
    have xp := (raw _).mpr ⟨i,x,iw,xi,rfl⟩
    refine ⟨_,(fm.2 _ xp).1,⟨_,rfl,(fm.2 _ xp).2⟩,?_⟩
    rintro y _ ⟨_,rfl,hit⟩
    exact (map_at fm hit).symm)
  have read x (xi : V.mem x (V.app L i)) : V.app JW x = V.app f (V.ordered i x) := by
    obtain ⟨_,rfl,t⟩ := row _ xi
    exact (map_at fm t).symm
  obtain ⟨a,aa⟩ := d.arrow _ _ iw iw (.inl rfl)
  have test (b : Bool) (x y : V.obj) (xi : V.mem x (V.app L i)) (yi : V.mem y (V.app L i)) : LimitEvent V L J b i x i y ↔ LimitTest V b x y := by
    have h := (limit_event_at_arbitrary_receiver (same := b) d iw iw iw (.inl rfl) (.inl rfl) xi yi).trans
      (event_at_given_stage (same := b) d iw iw iw (.inl rfl) (.inl rfl) aa aa xi yi)
    rw [actual_diagram_loop_id d iw aa _ xi,actual_diagram_loop_id d iw aa _ yi] at h
    exact h
  refine ⟨JW,jm,?_,read,?_⟩
  · intro x y xi yi a
    rw [read _ xi,read _ yi] at a
    exact (test true _ _ xi yi).mp ((eq _ _ xi yi).mp a)
  · intro x y xi yi
    rw [read _ xi,read _ yi]
    exact (mem _ _ xi yi).trans (test false _ _ xi yi)

end IU13B2.Dyadic.InternalTree.Loom
