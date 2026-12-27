import IU13BLzIntervalsProduct

/-! The model's own closed intervals with the subspace topology and its
internally generated Borel events. -/
namespace IU13B.ModelBT.Line.Intervals
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}} {L : Line M} {X I t r b f a c x : M.obj}

def Segment (M : ZFCModel.{u}) (X order a c I : M.obj) : Prop :=
  ∀ z, M.mem z I ↔ M.mem z X ∧ (a = z ∨ M.atPair order a z) ∧ (z = c ∨ M.atPair order z c)

def Part (M : ZFCModel.{u}) (I V U : M.obj) : Prop :=
  ∀ x, M.mem x U ↔ M.mem x I ∧ M.mem x V

def Subspace (M : ZFCModel.{u}) (I t r : M.obj) : Prop :=
  ∀ U, M.mem U r ↔ ∃ V, M.mem V t ∧ Part M I V U

theorem segment (L : Line M) (a c : M.obj) :
    ∃ I, Segment M L.X L.order a c I :=
  M.cut L.X (push a (push c (M.env L.order))) (fun s =>
    (s 1 = s 0 ∨ M.atPair (s 3) (s 1) (s 0)) ∧
    (s 0 = s 2 ∨ M.atPair (s 3) (s 0) (s 2))) (by int16410)

theorem part (I V : M.obj) : ∃ U, Part M I V U :=
  M.cut I (M.env V) (fun a => M.mem (a 0) (a 1)) (by int16410)

theorem subspace (I t : M.obj) : ∃ r b, Subspace M I t r ∧ Generated M I r b := by
  obtain ⟨R,h⟩ := M.cut (M.power I) (push t (M.env I))
    (fun a => ∃ V, M.mem V (a 1) ∧ Part M (a 2) V (a 0)) (by unfold Part; int16410)
  have sub (U) (m : M.mem U R) := (M.laws.power_spec _ _).mp ((h _).mp m).1
  obtain ⟨S,k⟩ := generated M sub
  refine ⟨R,S,fun U => ⟨fun m => ((h _).mp m).2,?_⟩,k⟩
  rintro ⟨V,m,p⟩
  exact (h _).mpr ⟨(M.laws.power_spec _ _).mpr (fun x n => ((p x).mp n).1),V,m,p⟩

theorem sub_part {V : M.obj} (u : Subspace M I t r) (v : M.mem V t) :
    ∃ W, M.mem W r ∧ Part M I V W := by
  obtain ⟨W,h⟩ := part (M := M) I V
  exact ⟨W,(u _).mpr ⟨V,v,h⟩,h⟩

theorem inclusion (u : Subspace M I t r) (h : M.sub I X) :
    ∃ i, Cont M I r X t i ∧ ∀ x, M.mem x I → M.app i x = x := by
  obtain ⟨i,d⟩ := M.relate I X (M.env X) (fun s => s 1 = s 0) (by int16410)
  obtain ⟨m,n⟩ := d.map fun x hx => ⟨x,h _ hx,rfl,fun _ _ y => y⟩
  change ∀ x, M.mem x I → M.app i x = x at n
  refine ⟨i,⟨m,?_⟩,n⟩
  intro V v
  obtain ⟨W,p,q⟩ := sub_part u v
  exact ⟨W,p,fun x => (q _).trans (and_congr_right fun hx => by rw [n x hx])⟩

structure Clamp (M : ZFCModel.{u}) (L : Line M) (a c I f : M.obj) : Prop where
  map : M.Map f L.X I
  left : ∀ x, M.mem x L.X → L.lt x a → M.app f x = a
  right : ∀ x, M.mem x L.X → L.lt c x → M.app f x = c
  fixed : ∀ x, M.mem x I → M.app f x = x

theorem outside (l : L.Valid) (ha : M.mem a L.X) (hc : M.mem c L.X)
    (s : Segment M L.X L.order a c I) (hx : M.mem x L.X) (n : ¬ M.mem x I) :
    L.lt x a ∨ L.lt c x := by
  by_cases d : L.lt x a
  · exact .inl d
  · exact .inr (Classical.byContradiction fun e =>
      n ((s _).mpr ⟨hx,to_left l ha hx d,to_left l hx hc e⟩))

theorem exists_clamp (l : L.Valid) (ha : M.mem a L.X) (hc : M.mem c L.X) (le : L.le a c)
    (s : Segment M L.X L.order a c I) : ∃ f, Clamp M L a c I f := by
  obtain ⟨r',h⟩ := M.relate L.X I (push L.order (push a (push c (M.env I)))) (fun u =>
    (M.atPair (u 2) (u 0) (u 3) → u 1 = u 3) ∧
    (M.atPair (u 2) (u 4) (u 0) → u 1 = u 4) ∧
    (M.mem (u 0) (u 5) → u 1 = u 0)) (by int16410)
  change M.Rel L.X I r' (fun x y => (L.lt x a → y = a) ∧
    (L.lt c x → y = c) ∧ (M.mem x I → y = x)) at h
  obtain ⟨g,m,k⟩ := select h fun x hx => by
    by_cases n : M.mem x I
    · obtain ⟨_,w,v⟩ := (s _).mp n
      exact ⟨x,n,fun d => (not_back l d w).elim,fun d => (not_back l d v).elim,fun _ => rfl⟩
    · rcases outside l ha hc s hx n with e|e
      · exact ⟨a,(s _).mpr ⟨ha,.inl rfl,le⟩,fun _ => rfl,
          fun y => (not_back l (chain_lt l y e) le).elim,fun p => (n p).elim⟩
      · exact ⟨c,(s _).mpr ⟨hc,le,.inl rfl⟩,
          fun y => (not_back l (chain_lt l e y) le).elim,fun _ => rfl,fun p => (n p).elim⟩
  exact ⟨g,m,fun _ z => (k _ z).1,fun _ z => (k _ z).2.1,fun x z =>
    (k _ ((s _).mp z).1).2.2 z⟩

end IU13B.ModelBT.Line.Intervals
