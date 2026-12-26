import IU862NativePhysicalRectangleLaw

/-! Disjoint roster of the actual head sections, with the same head
word labels used by the independent first-row probability. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6800000
set_option maxRecDepth 7300
variable {Γ : Type u} {A : Ctx M Γ}

def PhysicalHeadCell (M : Model.{u}) (E : M.obj) (h j : N M) :=
  if IU821FO.Level h j then PhysicalRectangle M (PhysicalSection M E (WordTape j)) h (WordTape j)
  else M.empty

theorem vPhysicalHeadCell {E : Γ → M.obj} {h j : Γ → N M}
    (dE : V A E) (dh : Num A h) (dj : Num A j) :
    V A (fun t => PhysicalHeadCell M (E t) (h t) (j t)) :=
  V.ite (dWordLevel dh dj)
    (vPhysicalRectangle (vPhysicalSection dE (rvWordTape dj)) dh (rvWordTape dj)) (V.const _)

def PhysicalHeadRoster (M : Model.{u}) (E : M.obj) (h : N M) :=
  InternalGraph M M.omega (fun j => PhysicalHeadCell M E h (asN M j))

theorem physicalHeadRoster_graph (E : M.obj) (h : N M) :
    GraphOn M M.omega (PhysicalHeadRoster M E h) (fun j => PhysicalHeadCell M E h (asN M j)) :=
  internal_graph_spec (vPhysicalHeadCell (V.const E) (Num.const h) (Num.norm (V.root M)))

theorem physicalHeadRoster_read (E : M.obj) (h j : N M) :
    read M (PhysicalHeadRoster M E h) j.v = PhysicalHeadCell M E h j := by
  rw [at_read (physicalHeadRoster_graph E h) j.ok,asN_v]

theorem physicalHeadRoster_disjoint (E : M.obj) (h : N M) :
    DisjointRoster M (PhysicalHeadRoster M E h) := by
  intro i j ne z both
  obtain ⟨a,b⟩ := both
  rw [physicalHeadRoster_read,PhysicalHeadCell] at a b
  split at a <;> split at b
  · rename_i hi hj
    have l := ((physicalRectangle_spec _ _ _ _).mp a).2.1
    have r := ((physicalRectangle_spec _ _ _ _).mp b).2.1
    exact ne_of_lt ne (wordCylinder_unique hi hj l r)
  · exact M.empty_spec _ b
  · exact M.empty_spec _ a
  · exact M.empty_spec _ a

theorem physicalHeadCell_mem_iff {E : M.obj} {k h : N M} (g : GridDecided M E k)
    (kh : k ≤ h) {j : N M} (lev : IU821FO.Level h j) (z : Real M) :
    M.mem z.v (PhysicalHeadCell M E h j) ↔
      TapePrefix M h (WordTape j) (IU881.row M z 0) ∧ M.mem z.v (TapeImage M E) := by
  rw [PhysicalHeadCell,ite_eq_left lev,physicalRectangle_spec,view_eq,
    and_iff_right ((C_spec _).mpr ⟨z,rfl⟩)]
  apply and_congr_right
  intro f
  rw [physicalSection_same_head g (tape_prefix_lower f kh),physicalSection_iff,headTail_eta]

theorem physicalHeadRoster_union {E : M.obj} {k h : N M} (g : GridDecided M E k) (kh : k ≤ h) :
    RosterUnion M (PhysicalHeadRoster M E h) = TapeImage M E := by
  apply M.ext
  intro z
  rw [rosterUnion_spec]
  constructor
  · rintro ⟨hz,j,hj⟩
    rw [physicalHeadRoster_read] at hj
    by_cases lev : IU821FO.Level h j
    · obtain ⟨x,rfl⟩ := (C_spec _).mp hz
      exact ((physicalHeadCell_mem_iff g kh lev _).mp hj).2
    · exact (M.empty_spec _ (by simpa only [PhysicalHeadCell,ite_eq_right lev] using hj)).elim
  · intro hz
    have c := ((tapeImage_spec _ _).mp hz).1
    obtain ⟨x,rfl⟩ := (C_spec _).mp c
    let y := IU881.row M x 0
    let j := IU821FO.Cyl y h
    have lev : IU821FO.Level h j := ⟨y,rfl⟩
    have p : TapePrefix M h (WordTape j) y := by
      intro i l
      exact ((IU821FO.agreeCyl (wordTape_in j)) i l).symm
    exact ⟨c,j,by rw [physicalHeadRoster_read]; exact (physicalHeadCell_mem_iff g kh lev x).mpr ⟨p,hz⟩⟩

theorem physical_rectangle_clopen (n : N M) (x : Real M) {D : M.obj}
    (loc : TapeLocal M D (TailDepth n)) :
    InternallyClopen M (PhysicalRectangle M D (HeadDepth n) x) := by
  refine ⟨fun _ e => ((physicalRectangle_spec _ _ _ _).mp e).1,n,?_⟩
  intro z t ht
  have both := (tape_prefix_exact_head_tail n z t).mp ht
  have zx : M.mem z.v (IU882.C M) := (C_spec _).mpr ⟨z,rfl⟩
  have tx : M.mem t.v (IU882.C M) := (C_spec _).mpr ⟨t,rfl⟩
  simp only [physicalRectangle_spec,view_eq,and_iff_right zx,and_iff_right tx]
  apply and_congr
  · constructor
    · exact fun p i h => (p i h).trans (both.1 i h)
    · exact fun p i h => (p i h).trans (both.1 i h).symm
  · exact loc _ _ both.2

theorem physicalHeadRoster_borel {E : M.obj} {k n : N M}
    (g : GridDecided M E k) (kt : GridDepth k ≤ TailDepth n) :
    Maps M M.omega (ActualBorel M) (PhysicalHeadRoster M E (HeadDepth n)) := by
  apply maps_of_graph (physicalHeadRoster_graph E (HeadDepth n))
  intro j _
  unfold PhysicalHeadCell
  split
  · have d : TapeLocal M (PhysicalSection M E (WordTape (asN M j))) (GridDepth k) :=
      gridTape_local (section_grid_decided g (append_raw_mem (empty_raw_prefix M) _))
    obtain ⟨s,_,l⟩ := physical_rectangle_clopen n (WordTape (asN M j)) (tapeLocal_mono d kt)
    exact actualBorel_open ⟨s,tapeLocal_open l⟩
  · exact borel_empty M

theorem headHigh_local_from_grid {laws E : M.obj} {k : N M} (g : GridDecided M E k) (q : QPos M) :
    TapeLocal M (HeadHigh M laws E q) k := by
  intro x y h
  have xx : M.mem x.v (IU882.C M) := (C_spec _).mpr ⟨x,rfl⟩
  have yy : M.mem y.v (IU882.C M) := (C_spec _).mpr ⟨y,rfl⟩
  simp only [headHigh_spec,and_iff_right xx,and_iff_right yy]
  change cutHas (OuterCandidate M (ProductClopen M (ShiftLawBank M laws 1))
    (PhysicalSection M E x)) q ↔ cutHas (OuterCandidate M (ProductClopen M (ShiftLawBank M laws 1))
    (PhysicalSection M E y)) q
  rw [physicalSection_same_head g h]

theorem headHigh_clopen_from_grid {laws E : M.obj} {k : N M} (g : GridDecided M E k) (q : QPos M) :
    InternallyClopen M (HeadHigh M laws E q) :=
  ⟨fun _ e => ((headHigh_spec _ _ _ _).mp e).1,k,headHigh_local_from_grid g q⟩

end IU862.Native.Arithmetic
end
