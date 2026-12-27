import IU881ObservationBorel
import IU862FairUnique

/-! Every canonical observed word splits into its two actual child cells,
also after intersecting with an arbitrary raw cylinder on the same tape. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift IU821FO IU862.Native.Arithmetic IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4300000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}
         {G B μ X Y Z : M.obj} {p : Real M} {n w : N M}

def inputCell (M : Model.{u}) (a : N M) := TapeCylinder M (lo a) (unword a)

theorem inputCell_spec (a : N M) (t : M.obj) :
    M.mem t (inputCell M a) ↔ M.mem t (IU882.C M) ∧ InCyl (view M t) a := by
  rw [inputCell,tapeCylinder_spec]
  exact and_congr_right fun _ => ⟨(unword_cyl a).transfer,(unword_cyl a).same⟩

theorem inputCell_eq (a : Real M) (k : N M) : inputCell M (Cyl a k) = TapeCylinder M k a := by
  apply M.ext
  intro t
  rw [inputCell_spec,tapeCylinder_spec]
  exact and_congr_right fun _ => ⟨agreeCyl,fun d => (own a k).transfer (by rwa [Cyl,lo_tab])⟩

theorem inputCellV (a : Num A i) : V A (fun t => inputCell M (i t)) := by
  apply V.spec (r:=fun t E => ∀ x, M.mem x E ↔ M.mem x (IU882.C M) ∧ InCyl (view M x) (i t))
  · apply D.all
    have x := V.last A.up
    exact (x.mem (V.last A).up).iff ((x.mem (V.const _)).and (inCylD (RV.view x) a.up.up))
  exact fun t E => ⟨fun d => M.ext _ _ (fun x => (d x).trans (inputCell_spec (i t) x).symm),
    by rintro rfl; exact inputCell_spec _⟩

def jointCell (M : Model.{u}) (G B : M.obj) (a w : N M) :=
  TapeMeet M (inputCell M a) (observationCell M G B w)

theorem jointCellV (G B : M.obj) (a : Num A i) (b : Num A j) :
    V A (fun t => jointCell M G B (i t) (j t)) :=
  vTapeMeet (inputCellV a) (observationCellV G B b)

theorem jointCell_spec (G B : M.obj) (a w : N M) (x : Real M) :
    M.mem x.v (jointCell M G B a w) ↔ InCyl x a ∧ InCyl (observation M G B x) w := by
  have h : M.mem x.v (IU882.C M) := (M.power_spec _ _).mpr x.sub
  rw [jointCell,tapeMeet_spec,inputCell_spec,observationCell_mem,view_eq,and_iff_right h,and_iff_right h]

theorem jointCell_borel (e : obstructs p G B) (a w : N M) :
    M.mem (jointCell M G B a w) (ActualBorel M) :=
  borel_meet (native_borel_cylinder _ _) (observationCell_borel e _)

theorem canonical_word (h : Level n w) (x : Real M) :
    InCyl x w ↔ w = Cyl x n := by
  obtain ⟨y,rfl⟩ := h
  exact ⟨fun a => cyl_eq (agreeCyl a),fun a => by rw [a]; exact own x n⟩

theorem next_word (h : Level n w) (x : Real M) {b : N M} (d : b = 0 ∨ b = 1) :
    InCyl x (extend w b) ↔ InCyl x w ∧ b = bit x n := by
  rw [canonical_word (child h d),canonical_word h,cyl_extend]
  exact ⟨extend_inj h ⟨x,rfl⟩,fun ⟨e,t⟩ => congrArg₂ extend e t⟩

def cellFork (M : Model.{u}) (X Y Z : M.obj) :=
  X = TapeUnion M Y Z ∧ (∀ t, ¬ (M.mem t Y ∧ M.mem t Z)) ∧ M.sub Y X ∧ M.sub Z X

theorem fork_intro (e : ∀ t, M.mem t X ↔ M.mem t Y ∨ M.mem t Z)
    (d : ∀ t, ¬ (M.mem t Y ∧ M.mem t Z)) : cellFork M X Y Z :=
  ⟨M.ext _ _ (fun t => (e t).trans (tapeUnion_spec _ _ _).symm),d,
    fun t a => (e t).mpr (.inl a),fun t a => (e t).mpr (.inr a)⟩

theorem observation_fork (G B : M.obj) (h : Level n w) :
    cellFork M (observationCell M G B w) (observationCell M G B (extend w 0))
      (observationCell M G B (extend w 1)) := by
  apply fork_intro
  · intro t
    simp only [observationCell_mem,next_word h _ (Or.inl (rfl : (0 : N M) = 0)),
      next_word h _ (Or.inr (rfl : (1 : N M) = 1))]
    constructor
    · rintro ⟨a,b⟩
      unfold bit
      split
      · exact .inr ⟨a,b,rfl⟩
      · exact .inl ⟨a,b,rfl⟩
    rintro (⟨a,b,_⟩|⟨a,b,_⟩) <;> exact ⟨a,b⟩
  intro t
  rintro ⟨a,b⟩
  have l := ((next_word h _ (.inl rfl)).mp ((observationCell_mem _ _ _ _).mp a).2).2
  have r := ((next_word h _ (.inr rfl)).mp ((observationCell_mem _ _ _ _).mp b).2).2
  exact nz (r.trans l.symm)

theorem joint_fork (G B : M.obj) (a : N M) (h : Level n w) :
    cellFork M (jointCell M G B a w) (jointCell M G B a (extend w 0))
      (jointCell M G B a (extend w 1)) := by
  obtain ⟨e,d,_⟩ := observation_fork G B h
  apply fork_intro
  · intro t
    simp only [jointCell,tapeMeet_spec,e,tapeUnion_spec]
    exact and_or_left
  intro t z
  exact d t ⟨((tapeMeet_spec _ _ _).mp z.1).2,((tapeMeet_spec _ _ _).mp z.2).2⟩

theorem fork_mass (m : BorelProbability M μ) (f : cellFork M X Y Z)
    (b : M.mem Y (ActualBorel M)) (c : M.mem Z (ActualBorel M)) :
    read M μ X = CutAdd M (read M μ Y) (read M μ Z) := by
  rw [f.1,probability_add_two m b c f.2.1]

end IU881.Freeze
