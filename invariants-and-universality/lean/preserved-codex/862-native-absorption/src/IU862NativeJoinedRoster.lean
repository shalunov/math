import IU862NativePhysicalSection

/-! Match each physical joined cylinder to the actual tail-word
roster. The quotient law is not used in this construction. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Arithmetic
open IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6800000
set_option maxRecDepth 7300

variable {Γ : Type u} {A : Ctx M Γ}

theorem rvTailTape {x : Γ → Real M} (dx : RV A x) : RV A (fun t => TailTape M (x t)) :=
  (fnTailBit dx).tape

def PhysicalRectangle (M : Model.{u}) (D : M.obj) (h : N M) (x : Real M) :=
  collect M (fun z => M.mem z (IU882.C M) ∧
    (TapePrefix M h x (IU881.row M (view M z) 0) ∧ M.mem (TailTape M (view M z)).v D))

theorem physicalRectangle_spec (D : M.obj) (h : N M) (x : Real M) (z : M.obj) :
    M.mem z (PhysicalRectangle M D h x) ↔ M.mem z (IU882.C M) ∧
      (TapePrefix M h x (IU881.row M (view M z) 0) ∧ M.mem (TailTape M (view M z)).v D) :=
  collect_spec _ (sep _ ((dTapePrefix (Num.const h) (RV.const x)
    (IU881.rowV (RV.view (V.root M)) (Num.const 0))).and
    ((rvTailTape (RV.view (V.root M))).v.mem (V.const D)))) _

theorem vPhysicalRectangle {D : Γ → M.obj} {h : Γ → N M} {x : Γ → Real M}
    (dD : V A D) (dh : Num A h) (dx : RV A x) :
    V A (fun t => PhysicalRectangle M (D t) (h t) (x t)) := by
  apply V.spec (r:=fun t R => ∀ z, M.mem z R ↔ M.mem z (IU882.C M) ∧
    TapePrefix M (h t) (x t) (IU881.row M (view M z) 0) ∧ M.mem (TailTape M (view M z)).v (D t))
  · apply IU823FO.D.all
    let z := V.last A.up
    exact (z.mem (V.last A).up).iff ((z.mem (V.const _)).and
      ((dTapePrefix dh.up.up dx.up.up (IU881.rowV (RV.view z) (Num.const 0))).and
      ((rvTailTape (RV.view z)).v.mem dD.up.up)))
  · exact fun t R => ⟨fun e => M.ext _ _ fun z => (e z).trans (physicalRectangle_spec _ _ _ _).symm,
      by rintro rfl; exact physicalRectangle_spec _ _ _⟩

theorem physicalRectangle_empty (h : N M) (x : Real M) :
    PhysicalRectangle M M.empty h x = M.empty := by
  apply M.ext
  intro z
  rw [physicalRectangle_spec]
  exact ⟨fun hz => (M.empty_spec _ hz.2.2).elim,fun hz => (M.empty_spec _ hz).elim⟩

theorem physicalRectangle_eq_cyl (n : N M) (x y : Real M) :
    PhysicalRectangle M (TapeCylinder M (TailDepth n) y) (HeadDepth n) x =
      TapeCylinder M n (HeadTailInterleave x y) := by
  apply M.ext
  intro z
  rw [tapeCylinder_spec,physicalRectangle_spec]
  apply and_congr_right
  intro hz
  obtain ⟨r,rfl⟩ := (C_spec _).mp hz
  simp only [view_eq]
  rw [tape_prefix_exact_head_tail n (HeadTailInterleave x y) r,firstRowInterleave,tailRowInterleave,tapeCylinder_spec,view_eq,
    and_iff_right ((C_spec _).mpr ⟨TailTape M r,rfl⟩)]

def JoinedRoster (M : Model.{u}) (D : M.obj) (n : N M) (x : Real M) :=
  InternalGraph M M.omega (fun j => PhysicalRectangle M
    (LabelCylinder M D (TailDepth n) (asN M j)) (HeadDepth n) x)

theorem joinedRoster_graph (D : M.obj) (n : N M) (x : Real M) :
    GraphOn M M.omega (JoinedRoster M D n x) (fun j => PhysicalRectangle M
      (LabelCylinder M D (TailDepth n) (asN M j)) (HeadDepth n) x) :=
  internal_graph_spec (vPhysicalRectangle (vLabelCylinder (V.const D)
    (Num.const (TailDepth n)) (Num.norm (V.root M))) (Num.const (HeadDepth n)) (RV.const x))

theorem joinedRoster_read (D : M.obj) (n : N M) (x : Real M) (j : N M) :
    read M (JoinedRoster M D n x) j.v =
      PhysicalRectangle M (LabelCylinder M D (TailDepth n) j) (HeadDepth n) x := by
  rw [at_read (joinedRoster_graph D n x) j.ok,asN_v]

theorem joined_roster_borel (D : M.obj) (n : N M) (x : Real M) :
    Maps M M.omega (ActualBorel M) (JoinedRoster M D n x) := by
  apply maps_of_graph (joinedRoster_graph D n x)
  intro i _
  unfold LabelCylinder
  split
  · rw [physicalRectangle_eq_cyl]
    obtain ⟨s,_,l⟩ := tapeCylinder_clopen n (HeadTailInterleave x (WordTape (asN M i)))
    exact actualBorel_open ⟨s,tapeLocal_open l⟩
  · rw [physicalRectangle_empty]
    exact borel_empty M

theorem joined_roster_disjoint (D : M.obj) (n : N M) (x : Real M) :
    DisjointRoster M (JoinedRoster M D n x) := by
  intro i j lt z both
  obtain ⟨u,v⟩ := both
  rw [joinedRoster_read,physicalRectangle_spec] at u v
  apply labelRoster_disjoint D (TailDepth n) i j lt (TailTape M (view M z)).v
  simpa only [labelRoster_read] using And.intro u.2.2 v.2.2

theorem joined_roster_union {D : M.obj} (n : N M) (x : Real M)
    (d : M.sub D (IU882.C M)) (loc : TapeLocal M D (TailDepth n)) :
    RosterUnion M (JoinedRoster M D n x) = PhysicalRectangle M D (HeadDepth n) x := by
  apply M.ext
  intro z
  rw [rosterUnion_spec,physicalRectangle_spec]
  have c : M.mem (TailTape M (view M z)).v (IU882.C M) := (C_spec _).mpr ⟨_,rfl⟩
  have eq := labelRoster_union d loc
  constructor
  · rintro ⟨hz,j,hj⟩
    rw [joinedRoster_read,physicalRectangle_spec] at hj
    refine ⟨hz,hj.2.1,?_⟩
    rw [← eq,rosterUnion_spec]
    exact ⟨c,j,by rw [labelRoster_read]; exact hj.2.2⟩
  · rintro ⟨hz,hx,ht⟩
    rw [← eq,rosterUnion_spec] at ht
    obtain ⟨_,j,hj⟩ := ht
    rw [labelRoster_read] at hj
    exact ⟨hz,j,by rw [joinedRoster_read,physicalRectangle_spec]; exact ⟨hz,hx,hj⟩⟩

end IU862.Native.Arithmetic
end
