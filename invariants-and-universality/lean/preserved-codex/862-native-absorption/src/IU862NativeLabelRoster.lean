import IU862NativePhysicalHeadTailStencil

/-! On the unaltered Cantor tapes, an internally clopen event is an
actual disjoint roster of literal prefix cylinders, indexed directly
by the model's natural word code. No external finite list is used. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6800000
set_option maxRecDepth 7300

variable {Γ : Type u} {C : Ctx M Γ}

theorem rvTapeCylinder {n : Γ → N M} {x : Γ → Real M} (dn : Num C n) (dx : RV C x) :
    V C (fun t => TapeCylinder M (n t) (x t)) := by
  apply V.spec (r:=fun t A => ∀ y, M.mem y A ↔
    M.mem y (IU882.C M) ∧ TapePrefix M (n t) (x t) (view M y))
  · apply D.all
    let y := V.last C.up
    exact (y.mem (V.last C).up).iff ((y.mem (V.const _)).and
      (dTapePrefix dn.up.up dx.up.up (RV.view y)))
  · exact fun t A => ⟨fun h => M.ext _ _ fun y => (h y).trans (tapeCylinder_spec _ _ y).symm,
      by rintro rfl; exact tapeCylinder_spec _ _⟩

theorem dWordLevel {n w : Γ → N M} (dn : Num C n) (dw : Num C w) :
    D C (fun t => IU821FO.Level (n t) (w t)) := by
  apply D.exR
  exact dw.up.eq (IU821FO.cylD (RV.view (V.last C)) dn.up)

theorem wordCylinder_unique {n i j : N M} {x : Real M}
    (a : IU821FO.Level n i) (b : IU821FO.Level n j)
    (u : TapePrefix M n (WordTape i) x) (v : TapePrefix M n (WordTape j) x) : i = j := by
  have t : TapePrefix M n (WordTape i) (WordTape j) := fun k e => (u k e).trans (v k e).symm
  have e := IU821FO.cyl_eq t
  rwa [wordTape_label a,wordTape_label b] at e

def LabelCylinder (M : Model.{u}) (E : M.obj) (n j : N M) :=
  if IU821FO.Level n j ∧ M.mem (WordTape j).v E then TapeCylinder M n (WordTape j) else M.empty

theorem vLabelCylinder {E : Γ → M.obj} {n j : Γ → N M}
    (dE : V C E) (dn : Num C n) (dj : Num C j) :
    V C (fun t => LabelCylinder M (E t) (n t) (j t)) :=
  V.ite ((dWordLevel dn dj).and ((rvWordTape dj).v.mem dE))
    (rvTapeCylinder dn (rvWordTape dj)) (V.const _)

def LabelRoster (M : Model.{u}) (E : M.obj) (n : N M) :=
  InternalGraph M M.omega (fun i => LabelCylinder M E n (asN M i))

theorem labelRoster_graph (E : M.obj) (n : N M) :
    GraphOn M M.omega (LabelRoster M E n) (fun i => LabelCylinder M E n (asN M i)) :=
  internal_graph_spec (vLabelCylinder (V.const E) (Num.const n) (Num.norm (V.root M)))

theorem labelRoster_read (E : M.obj) (n j : N M) :
    read M (LabelRoster M E n) j.v = LabelCylinder M E n j := by
  rw [at_read (labelRoster_graph E n) j.ok,asN_v]

theorem labelCylinder_clopen (E : M.obj) (n j : N M) : InternallyClopen M (LabelCylinder M E n j) := by
  unfold LabelCylinder
  split
  · exact tapeCylinder_clopen _ _
  · exact clopen_empty M

theorem labelRoster_borel (E : M.obj) (n : N M) :
    Maps M M.omega (ActualBorel M) (LabelRoster M E n) := by
  apply maps_of_graph (labelRoster_graph E n)
  intro i _
  obtain ⟨sub,_,loc⟩ := labelCylinder_clopen E n (asN M i)
  exact actualBorel_open ⟨sub,tapeLocal_open loc⟩

theorem labelRoster_disjoint (E : M.obj) (n : N M) : DisjointRoster M (LabelRoster M E n) := by
  intro i j lt z both
  have h := both.1
  have k := both.2
  rw [labelRoster_read,LabelCylinder] at h k
  split at h <;> split at k
  · rename_i hlev klev
    have x := ((tapeCylinder_spec _ _ _).mp h).2
    have y := ((tapeCylinder_spec _ _ _).mp k).2
    exact (ne_of_lt lt) (wordCylinder_unique hlev.1 klev.1 x y)
  · exact M.empty_spec _ k
  · exact M.empty_spec _ h
  · exact M.empty_spec _ h

theorem labelRoster_union {E : M.obj} (s : M.sub E (IU882.C M)) {n : N M}
    (loc : TapeLocal M E n) : RosterUnion M (LabelRoster M E n) = E := by
  apply M.ext
  intro z
  rw [rosterUnion_spec]
  constructor
  · rintro ⟨h,j,e⟩
    rw [labelRoster_read,LabelCylinder] at e
    split at e
    · rename_i ok
      have p := ((tapeCylinder_spec _ _ _).mp e).2
      obtain ⟨x,rfl⟩ := (C_spec _).mp h
      rw [view_eq] at p
      exact (loc _ _ p).mp ok.2
    · exact (M.empty_spec _ e).elim
  · intro e
    have c := s _ e
    obtain ⟨x,rfl⟩ := (C_spec _).mp c
    let j := IU821FO.Cyl x n
    have lev : IU821FO.Level n j := ⟨x,rfl⟩
    have pre : TapePrefix M n (WordTape j) x := by
      have eq := IU821FO.agreeCyl (wordTape_in j)
      intro k h
      exact (eq k h).symm
    have yes : IU821FO.Level n j ∧ M.mem (WordTape j).v E := ⟨lev,(loc _ _ pre).mpr e⟩
    refine ⟨c,j,?_⟩
    rw [labelRoster_read,LabelCylinder,ite_eq_left yes,tapeCylinder_spec,view_eq]
    exact ⟨c,pre⟩

theorem labelRoster_probability {μ E : M.obj} (law : BorelProbability M μ) {n : N M}
    (s : M.sub E (IU882.C M)) (loc : TapeLocal M E n) :
    read M μ E = CountableCutSum M (Values M μ (LabelRoster M E n)) := by
  calc
    _ = read M μ (RosterUnion M (LabelRoster M E n)) := congrArg (read M μ) (labelRoster_union s loc).symm
    _ = _ := law.2.2.2 _ (labelRoster_borel E n) (labelRoster_disjoint E n)

end IU862.Native.Arithmetic
end
