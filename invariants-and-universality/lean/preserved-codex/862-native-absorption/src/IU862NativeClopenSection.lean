import IU862NativeClopenCylinder

/-! The clopen premeasure gives the actual approximant masses for the
existing compact-section receiver. Any same-carrier Borel extension
with continuity from above must take the forced limit. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4300000
set_option maxRecDepth 5600

def TapeImage (M : Model.{u}) (E : M.obj) :=
  collect M fun x => M.mem x (C M) ∧ M.mem (Unflatten M (view M x)) E

theorem tapeImage_spec (E x : M.obj) : M.mem x (TapeImage M E) ↔
    M.mem x (C M) ∧ M.mem (Unflatten M (view M x)) E :=
  collect_spec _ (sep _ ((vUnflatten (RV.view (V.root M))).mem (V.const _))) _

variable {Γ : Type u} {A : Ctx M Γ}

theorem vTapeImage {E : Γ → M.obj} (dE : V A E) : V A (fun t => TapeImage M (E t)) := by
  apply V.spec (r:=fun t B => ∀ x, M.mem x B ↔ M.mem x (C M) ∧
    M.mem (Unflatten M (view M x)) (E t))
  · apply D.all
    let x := V.last A.up
    exact (x.mem (V.last A).up).iff ((x.mem (V.const _)).and
      ((vUnflatten (RV.view x)).mem dE.up.up))
  · exact fun t B => ⟨fun h => M.ext _ _ fun z => (h z).trans (tapeImage_spec _ z).symm,
      by rintro rfl; exact tapeImage_spec _⟩

theorem tapeImage_mono {F E : M.obj} (h : M.sub F E) :
    M.sub (TapeImage M F) (TapeImage M E) := by
  intro x e
  rw [tapeImage_spec] at e ⊢
  exact ⟨e.1,h _ e.2⟩

theorem tapeImage_flatten {E r : M.obj} (hr : M.mem r (RawSpace M M.omega)) :
    M.mem (Flatten M r).v (TapeImage M E) ↔ M.mem r E := by
  rw [tapeImage_spec,view_eq,unflatten_flatten hr,and_iff_right ((C_spec _).mpr ⟨_,rfl⟩)]

theorem gridTape_local {E : M.obj} {k : N M} (gr : GridDecided M E k) :
    TapeLocal M (TapeImage M E) (GridDepth k) := by
  intro a b l
  have ca : M.mem a.v (C M) := (C_spec _).mpr ⟨a,rfl⟩
  have cb : M.mem b.v (C M) := (C_spec _).mpr ⟨b,rfl⟩
  simp only [tapeImage_spec,view_eq,and_iff_right ca,and_iff_right cb]
  apply gr.2 _ _ (unflatten_raw a) (unflatten_raw b)
  apply tape_prefix_controls_grid
  rwa [flatten_unflatten,flatten_unflatten]

theorem gridTape_clopen {E : M.obj} {k : N M} (gr : GridDecided M E k) :
    InternallyClopen M (TapeImage M E) :=
  ⟨fun _ e => ((tapeImage_spec _ _).mp e).1,_,gridTape_local gr⟩

def TapeSectionBank (M : Model.{u}) (n : N M) (p K : M.obj) :=
  InternalGraph M M.omega (fun k => TapeImage M (Section M n p (GridHull M K (asN M k))))

theorem tapeSectionBank_read (n k : N M) (p K : M.obj) :
    read M (TapeSectionBank M n p K) k.v = TapeImage M (Section M n p (GridHull M K k)) := by
  let i := Num.norm (V.root M)
  have h : GraphOn M M.omega (TapeSectionBank M n p K)
      (fun k => TapeImage M (Section M n p (GridHull M K (asN M k)))) :=
    internal_graph_spec (vTapeImage (vSection (Num.const n) (V.const p) (vGridHull K i)))
  rw [at_read h k.ok,asN_v]

theorem tapeSectionBank_clopen {n : N M} {p : M.obj} (hp : M.mem p (RawSpace M n.v))
    (K : M.obj) (k : N M) : InternallyClopen M (read M (TapeSectionBank M n p K) k.v) := by
  rw [tapeSectionBank_read]
  exact gridTape_clopen (section_grid_decided (gridHull_gridDecided K k) hp)

theorem tapeSectionBank_decreasing (n : N M) (p K : M.obj) :
    Decreasing M (TapeSectionBank M n p K) := by
  intro i j h
  rw [tapeSectionBank_read,tapeSectionBank_read]
  apply tapeImage_mono
  intro x e
  rw [section_spec] at e ⊢
  exact ⟨e.1,gridHull_decreasing K h _ e.2⟩

theorem tapeSectionBank_intersection {K O : M.obj} (n : N M) (p : M.obj)
    (closed : CodedClosedRows M K O) (sub : M.sub K (RawSpace M M.omega)) (x : M.obj) :
    M.mem x (TapeImage M (Section M n p K)) ↔
      ∀ k : N M, M.mem x (read M (TapeSectionBank M n p K) k.v) := by
  simp only [tapeSectionBank_read,tapeImage_spec]
  constructor
  · intro h k
    exact ⟨h.1,(section_of_intersection closed sub _).mp h.2 k⟩
  · intro h
    exact ⟨(h 0).1,(section_of_intersection closed sub _).mpr (fun k => (h k).2)⟩

def ExtendsClopen (M : Model.{u}) (μ v : M.obj) :=
  ∀ E, InternallyClopen M E → read M μ E = read M v E

/-- The literal compact tail section has the greatest lower bound of
the physical clopen premeasure values. No product extension or
continuity assumption is silently constructed in this theorem. -/
theorem compact_section_forced_from_clopen {T zero add g Borel Cuts μ K O p : M.obj}
    {n : N M} (hp : M.mem p (RawSpace M n.v))
    (closed : CodedClosedRows M K O) (sub : M.sub K (RawSpace M M.omega))
    (clopen_borel : M.sub (ClopenSpace M) Borel)
    (section_borel : M.mem (TapeImage M (Section M n p K)) Borel)
    (above : MeasureAbove M Borel Cuts μ)
    (ext : ExtendsClopen M μ (ClopenLaw M T zero add g)) :
    CutInf M Cuts (Values M (ClopenLaw M T zero add g) (TapeSectionBank M n p K))
      (read M μ (TapeImage M (Section M n p K))) := by
  have gm : Maps M M.omega Borel (TapeSectionBank M n p K) := by
    apply maps_on_omega
    · let i := Num.norm (V.root M)
      have h : GraphOn M M.omega (TapeSectionBank M n p K)
          (fun k => TapeImage M (Section M n p (GridHull M K (asN M k)))) :=
        internal_graph_spec (vTapeImage (vSection (Num.const n) (V.const p) (vGridHull K i)))
      intro z
      exact (h z).trans (exists_congr fun j => and_congr_right fun hj => by simp only [at_read h hj])
    · intro k
      exact clopen_borel _ ((clopenSpace_spec _).mpr (tapeSectionBank_clopen hp K k))
  have q := above _ _ gm section_borel (tapeSectionBank_decreasing n p K)
    (tapeSectionBank_intersection n p closed sub)
  apply (cutInf_congr ?_).mp q
  intro k
  rw [values_read,values_read,ext _ (tapeSectionBank_clopen hp K k)]

end IU862.Native.Iteration.Raw
end
