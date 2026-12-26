import IU222List
open IU16410 IU823FO IU823FO.Machine
noncomputable section
namespace IU222FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}

def CountableIn (M : Model.{u}) (I : M.obj) :=
  ∃ f, (∀ i, M.mem i I → M.mem (read M f i) M.omega) ∧
    ∀ i j, M.mem i I → M.mem j I → read M f i = read M f j → i = j

/-- Internal function space, with no data outside the specified domain. -/
def ArrayOf (M : Model.{u}) (I : M.obj) (f : M.obj → M.obj) (g : M.obj) :=
  ∀ z, M.mem z g ↔ ∃ i, M.mem i I ∧ z = M.ordered i (f i)

def array (M : Model.{u}) (I : M.obj) (f : M.obj → M.obj) :=
  pick M.empty (ArrayOf M I f)

theorem array_spec {I : M.obj} {f : M.obj → M.obj} (d : V (base M) f) :
    ArrayOf M I f (array M I f) := by
  obtain ⟨g,h⟩ := replace I ((V.root _).ord d)
  have e : ArrayOf M I f g := h
  rw [array,pick_spec e (fun z hz => M.ext _ _ fun x => (hz x).trans (h x).symm)]
  exact e

theorem array_read {I g i : M.obj} {f : M.obj → M.obj}
    (h : ArrayOf M I f g) (hi : M.mem i I) : read M g i = f i := by
  apply pick_spec (p:=M.atPair g i) ((h _).mpr ⟨i,hi,rfl⟩)
  intro z hz
  obtain ⟨j,_,k⟩ := (h _).mp hz
  obtain ⟨rfl,e⟩ := op_inj (M:=M) k
  exact e

theorem array_eq {I g h : M.obj} {f p : M.obj → M.obj}
    (u : ArrayOf M I f g) (v : ArrayOf M I p h)
    (e : ∀ i, M.mem i I → f i = p i) : g = h := by
  apply M.ext
  intro z
  rw [u,v]
  exact ⟨fun ⟨i,hi,t⟩ => ⟨i,hi,by rw [← e i hi,t]⟩,
    fun ⟨i,hi,t⟩ => ⟨i,hi,by rw [e i hi,t]⟩⟩

def row (M : Model.{u}) (r i : M.obj) := view M (read M r i)
def Rows (M : Model.{u}) (I r : M.obj) :=
  ArrayOf M I (fun i => (row M r i).v) r
def rowsOf (M : Model.{u}) (I : M.obj) (f : M.obj → Real M) :=
  array M I (fun i => (f i).v)

theorem row_rowsOf {I i : M.obj} {f : M.obj → Real M}
    (d : RV (base M) f) (hi : M.mem i I) : row M (rowsOf M I f) i = f i := by
  rw [row,rowsOf,array_read (array_spec d.v) hi,view_eq]

theorem rows_rowsOf {I : M.obj} {f : M.obj → Real M}
    (d : RV (base M) f) : Rows M I (rowsOf M I f) := by
  have h := array_spec (I:=I) d.v
  intro z
  rw [show M.mem z (rowsOf M I f) ↔ _ from h z]
  exact ⟨fun ⟨i,hi,t⟩ => ⟨i,hi,by simpa only [row_rowsOf d hi] using t⟩,
    fun ⟨i,hi,t⟩ => ⟨i,hi,by simpa only [row_rowsOf d hi] using t⟩⟩

theorem rows_eq {I r s : M.obj} (hr : Rows M I r) (hs : Rows M I s)
    (e : ∀ i, M.mem i I → row M r i = row M s i) : r = s :=
  array_eq hr hs (fun i hi => congrArg Real.v (e i hi))

def restrict (M : Model.{u}) (J r : M.obj) := rowsOf M J (row M r)
def splice (M : Model.{u}) (I J r t : M.obj) :=
  rowsOf M I (fun i => row M (if M.mem i J then r else t) i)
def redraw (M : Model.{u}) (I r i : M.obj) (x : Real M) :=
  rowsOf M I (fun j => view M (if j=i then x.v else read M r j))

syntax "fu1" : tactic
macro_rules
 | `(tactic| fu1) => `(tactic| first
   | with_reducible apply V.degree | with_reducible apply RV.join
   | with_reducible apply V.ite | fo5)
macro "fu" : tactic => `(tactic| repeat' fu1)

variable {I J r s i j t : M.obj}

theorem restricted (M : Model.{u}) (J r : M.obj) : Rows M J (restrict M J r) :=
  rows_rowsOf (by unfold row; fu)
theorem restrict_at (hi : M.mem i J) (r : M.obj) :
    row M (restrict M J r) i = row M r i := row_rowsOf (by unfold row; fu) hi

theorem spliced (M : Model.{u}) (I J r t : M.obj) : Rows M I (splice M I J r t) :=
  rows_rowsOf (by unfold row; fu)
theorem splice_at (hi : M.mem i I) (J r t : M.obj) :
    row M (splice M I J r t) i = row M (if M.mem i J then r else t) i :=
  row_rowsOf (by unfold row; fu) hi

theorem redrawn (M : Model.{u}) (I r i : M.obj) (x : Real M) :
    Rows M I (redraw M I r i x) := rows_rowsOf (by fu)
theorem redraw_at (hj : M.mem j I) (r i : M.obj) (x : Real M) :
    row M (redraw M I r i x) j = if j=i then x else row M r j := by
  rw [redraw,row_rowsOf (by fu) hj]
  split <;> simp only [view_eq,row]

def Complement (M : Model.{u}) (I J K : M.obj) :=
  ∀ z, M.mem z K ↔ M.mem z I ∧ ¬ M.mem z J

theorem complement (M : Model.{u}) (I J : M.obj) : ∃ K, Complement M I J K :=
  sep I (p:=fun z => ¬ M.mem z J) (by fo)

theorem splice_inverse (hr : Rows M I r) (h : Complement M I J s) :
    splice M I J (restrict M J r) (restrict M s r) = r := by
  apply rows_eq (spliced _ _ _ _ _) hr
  intro j hj
  rw [splice_at hj]
  split
  next e => exact restrict_at e _
  next e => exact restrict_at ((h _).mpr ⟨hj,e⟩) _

theorem split_inverse (u : M.sub J I) (h : Complement M I J s)
    (hr : Rows M J r) (ht : Rows M s t) :
    restrict M J (splice M I J r t) = r ∧ restrict M s (splice M I J r t) = t := by
  constructor
  · apply rows_eq (restricted _ _ _) hr
    intro j hj
    rw [restrict_at hj,splice_at (u _ hj),ite_eq_left hj]
  · apply rows_eq (restricted _ _ _) ht
    intro j hj
    obtain ⟨a,b⟩ := (h j).mp hj
    rw [restrict_at hj,splice_at a,ite_eq_right b]

def X (M : Model.{u}) (a r i : M.obj) := join (row M a i) (row M r i)
def draw (M : Model.{u}) (I a r : M.obj) :=
  array M I (fun i => degree (X M a r i))
def DegreesAt (M : Model.{u}) (I b : M.obj) :=
  ArrayOf M I (read M b) b ∧ ∀ i, M.mem i I → ∃ x : Real M, degree x = read M b i
def FiniteOutput (M : Model.{u}) (I H : M.obj) :=
  ∀ b, DegreesAt M I b → FiniteIn M (read M H b) ∧ DegreeSet M (read M H b)

theorem drawn (M : Model.{u}) (I a r : M.obj) :
    ArrayOf M I (fun i => degree (X M a r i)) (draw M I a r) :=
  array_spec (by unfold X row; fu)

theorem draw_degrees (M : Model.{u}) (I a r : M.obj) : DegreesAt M I (draw M I a r) := by
  have h := drawn M I a r
  refine ⟨?_,fun i hi => ⟨_,(array_read h hi).symm⟩⟩
  intro z
  rw [h z]
  exact ⟨fun ⟨i,hi,t⟩ => ⟨i,hi,by rw [array_read h hi,t]⟩,
    fun ⟨i,hi,t⟩ => ⟨i,hi,by rw [array_read h hi] at t; exact t⟩⟩

theorem draw_congr {a : M.obj}
    (e : ∀ i, M.mem i I → degree (row M r i) = degree (row M s i)) :
    draw M I a r = draw M I a s := by
  apply array_eq (drawn _ _ _ _) (drawn _ _ _ _)
  intro i hi
  obtain ⟨l,p⟩ := (degree_eq _ _).mp (e i hi)
  exact (degree_eq _ _).mpr ⟨join_le (join_l _ _) (l.trans (join_r _ _)),
    join_le (join_l _ _) (p.trans (join_r _ _))⟩

theorem output_roster {H : M.obj} (h : FiniteOutput M I H) (a r : M.obj) :
    ∃ g, Sequence M g ∧ ∀ z, M.mem z (M.sUnion (read M H (draw M I a r))) ↔
      ∃ j : N M, M.atPair g j.v z :=
  entire_roster (h _ (draw_degrees _ _ _ _)).1 (h _ (draw_degrees _ _ _ _)).2
end IU222FO
