import D8111Recursion

/-! The set-valued evaluation is a unique internal function with
domain omega. Its columns are actual events in the chart box. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}

variable (B : Basis C)
def column (r : Real M) (w : N M) :=
  Chart.part M C.box (fun z => low B r z w)

theorem column_spec (r : Real M) (w : N M) (z : M.obj) :
    M.mem z (column B r w) ↔ M.mem z C.box ∧ low B r z w :=
  Chart.part_spec (lowD B (RV.const r) (V.root M) (Num.const w)) z
theorem column_sub (r : Real M) (w : N M) : M.sub (column B r w) C.box :=
  fun z t => ((column_spec B r w z).mp t).1
theorem column_test (r : Real M) (w : N M) (v : C.X) :
    C.test (column B r w) v ↔ low B r (C.addr v) w :=
  (column_spec B r w _).trans (and_iff_right (C.bound v))
theorem columnD (r : RV A x) (w : Num A i) :
    V A (fun t => column B (x t) (i t)) := by
  apply V.pick (r:=fun t E => ∀ z, M.mem z E ↔ M.mem z C.box ∧ low B (x t) z (i t))
    (V.const _)
  apply D.all
  let z := V.last A.up
  exact (z.mem (V.last A).up).iff ((z.mem (V.const _)).and (lowD B r.up.up z w.up.up))

def ExactSeq (M : Model.{u}) (G : M.obj) :=
  ∀ z, M.mem z G ↔ ∃ i : N M, z = M.ordered i.v (read M G i.v)
theorem exact_seq {f : N M → M.obj} (d : V (base M) (fun z => f (asN M z))) :
    ∃ G : M.obj, ExactSeq M G ∧ ∀ i : N M, read M G i.v = f i := by
  obtain ⟨G,g⟩ := replace M.omega ((V.root _).ord d)
  have atI (i : N M) : read M G i.v = f i := by
    refine pick_spec (p:=M.atPair G i.v) ((g _).mpr ⟨_,i.ok,by rw [asN_v]⟩) ?_
    intro v t
    obtain ⟨x,_,u⟩ := (g _).mp t
    obtain ⟨rfl,k⟩ := op_inj (M:=M) u
    rwa [asN_v] at k
  refine ⟨G,fun z => (g _).trans ?_,atI⟩
  constructor
  · rintro ⟨x,h,rfl⟩
    let i : N M := ⟨x,h⟩
    exact ⟨i,by rw [atI,show x = i.v from rfl,asN_v]⟩
  rintro ⟨i,rfl⟩
  exact ⟨_,i.ok,by rw [atI,asN_v]⟩

def Evaluation (r : Real M) (G : M.obj) :=
  ExactSeq M G ∧ ∀ (w : N M) (z : M.obj),
    M.mem z (read M G w.v) ↔ M.mem z C.box ∧
      gate B z (tag r w) w (fun v => M.mem z (read M G v.v)) (fun v => M.mem z (read M G v.v))

theorem value_eq (r : Real M) (h : Well r) {G : M.obj} (g : Evaluation B r G) (w : N M) :
    read M G w.v = column B r w := by
  apply h.induct (P:=fun w => read M G w.v = column B r w) _ _ w
  · let n := Num.norm (V.root M)
    exact ((V.const G).rd n.v).eq (columnD B (RV.const r) n)
  intro t ih
  apply M.ext
  intro z
  rw [g.2,column_spec]
  apply and_congr_right
  intro b
  have atChild (j) (a : active (tag r t) j) :
      M.mem z (read M G (child t j).v) ↔ low B r z (child t j) := by
    rw [ih j a,column_spec,and_iff_right b]
  rw [recurse B r z h t]
  exact ⟨gate_mono B (fun j p => (atChild j p).mp) (fun j p => (atChild j p).mpr),
    gate_mono B (fun j p => (atChild j p).mpr) (fun j p => (atChild j p).mp)⟩

def values (r : Real M) := pick M.empty
    (fun G => ExactSeq M G ∧ ∀ w : N M, read M G w.v = column B r w)
theorem seq_ext {G H : M.obj} (g : ExactSeq M G) (h : ExactSeq M H)
    (e : ∀ w : N M, read M G w.v = read M H w.v) : G = H := by
  apply M.ext
  intro z
  rw [g,h]
  exact exists_congr fun i => by rw [e]
theorem values_spec (r : Real M) :
    ExactSeq M (values B r) ∧ ∀ w : N M, read M (values B r) w.v = column B r w := by
  obtain ⟨G,g⟩ := exact_seq (f:=column B r) (columnD B (RV.const r) (Num.norm (V.root M)))
  unfold values
  rw [pick_spec (p:=fun H => ExactSeq M H ∧ ∀ w : N M, read M H w.v = column B r w)
    g (fun _ f => seq_ext f.1 g.1 (fun w => (f.2 w).trans (g.2 w).symm))]
  exact g

theorem valuesD (r : RV A x) : V A (fun t => values B (x t)) := by
  apply V.pick (r:=fun t G => ExactSeq M G ∧ ∀ w : N M, read M G w.v = column B (x t) w)
    (V.const _)
  apply D.and
  · unfold ExactSeq; fd
  apply D.allN
  let w := Num.norm (V.last A.up)
  exact ((V.last A).up.rd w.v).eq (columnD B r.up.up w)

theorem evaluation_exists (r : Real M) (h : Well r) : Evaluation B r (values B r) := by
  obtain ⟨e,d⟩ := values_spec B r
  refine ⟨e,fun w z => ?_⟩
  rw [d,column_spec]
  apply and_congr_right
  intro b
  have a : (fun v : N M => M.mem z (read M (values B r) v.v)) = low B r z := by
    funext v
    apply propext
    rw [d,column_spec,and_iff_right b]
  rw [a]
  exact recurse B r z h w

theorem evaluation_unique (r : Real M) (h : Well r) {G : M.obj}
    (g : Evaluation B r G) : G = values B r :=
  seq_ext g.1 (values_spec B r).1 fun w =>
    (value_eq B r h g w).trans ((values_spec B r).2 w).symm

theorem values_sequence {F : N M → Real M} (d : ListIn F) (h : ∀ i, Well (F i)) :
    ∃ G : M.obj, ExactSeq M G ∧ ∀ i : N M, Evaluation B (F i) (read M G i.v) := by
  obtain ⟨G,g,e⟩ := exact_seq (f:=fun i => values B (F i))
    (valuesD B (d (Num.norm (V.root M))))
  exact ⟨G,g,fun i => by rw [e]; exact evaluation_exists B _ (h i)⟩

end IU8111DC
