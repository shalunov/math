import IU641Roster
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


def BasicTest (M : Model.{u}) (R : M.obj) (k n : N M) (x : M.obj) :=
  M.mem x (cantor M) ∧ ∃ t, M.mem (cp n t).v (arr M R k) ∧
    ∀ i, i < lo t → (M.mem i.v x ↔ look t i ≠ 0)

def chartOpen (M : Model.{u}) (R : M.obj) (k n : N M) :=
  pick M.empty fun U => ∀ t, M.mem t U ↔ ∃ x, BasicTest M R k n x ∧
    t = M.ordered (arm M k 0 x) (arm M k 1 x)

theorem chartV (R : M.obj) {k n : Γ → N M} (hk : Num A k) (hn : Num A n) :
    V A (fun a => chartOpen M R (k a) (n a)) := by
  unfold chartOpen
  apply V.pick (V.const _)
  unfold BasicTest arr
  repeat' first | with_reducible apply armV | with_reducible apply Num.look | fo2

theorem chart_spec (M : Model.{u}) (R : M.obj) (k n : N M) (t : M.obj) :
    M.mem t (chartOpen M R k n) ↔ ∃ x, BasicTest M R k n x ∧
      t = M.ordered (arm M k 0 x) (arm M k 1 x) := by
  apply pick_set
  obtain ⟨B,b⟩ := sep (cantor M) (p:=BasicTest M R k n) (by unfold BasicTest; fw)
  obtain ⟨U,g⟩ := replace B ((armV (Num.const k) (Num.const 0) (V.root M)).ord
    (armV (Num.const k) (Num.const 1) (V.root M)))
  exact ⟨U,fun y => (g _).trans (exists_congr fun x =>
    and_congr ((b _).trans ⟨And.right,fun h => ⟨h.1,h⟩⟩) Iff.rfl)⟩

def tests (M : Model.{u}) (R : M.obj) :=
  pick M.empty (IsSeq fun n => chartOpen M R (lo n) (hi n))

theorem tests_at (M : Model.{u}) (R : M.obj) (k n : N M) :
    read M (tests M R) (cp k n).v = chartOpen M R k n := by
  have e : IsSeq (fun i => chartOpen M R (lo i) (hi i)) (tests M R) := by
    apply pick_set
    apply seq_exists
    apply chartV <;> fd
  rw [seq_read e,lo_cp,hi_cp]

theorem pass_iff (M : Model.{u}) (R : M.obj) (k : N M) (x y : M.obj) :
    Pass M (tests M R) k x y ↔ ∃ a, M.mem a (cantor M) ∧ Through M (arr M R k) a ∧
      x = arm M k 0 a ∧ y = arm M k 1 a := by
  constructor
  · intro h
    have atn (n) := h n
    have p := atn 0
    rw [tests_at,chart_spec] at p
    obtain ⟨a,⟨ha,_⟩,eq⟩ := p
    obtain ⟨l,r⟩ := op_inj (M:=M) eq
    refine ⟨a,ha,?_,l,r⟩
    intro n
    have m := atn n
    rw [tests_at,chart_spec] at m
    obtain ⟨b,⟨hb,t⟩,e⟩ := m
    obtain ⟨u,v⟩ := op_inj (M:=M) e
    obtain rfl := arm_inj k ha hb (l.symm.trans u) (r.symm.trans v)
    exact t
  · rintro ⟨a,ha,h,rfl,rfl⟩ n
    rw [tests_at,chart_spec]
    exact ⟨a,⟨ha,h n⟩,rfl⟩

theorem trigger (ad : AD M) (f : M.obj) :
    ∃ z R, M.mem z (X3 M) ∧ M.mem R (grid M) ∧
      (∀ k, DenseCode M (arr M R k)) ∧ Avoids M (tests M R) f z := by
  obtain ⟨z,R,_,hz,g,h⟩ := binary_roster ad f
  refine ⟨_,R,hz,g,fun k => (h k).2.1,?_⟩
  intro k x y _ ne p eq
  obtain ⟨a,ha,u,rfl,rfl⟩ := (pass_iff _ _ _ _ _).mp p
  exact ((h k).2.2 _ ha u).mp ((fiber_spec M _ _ _ _).mpr
    ⟨ha,fun e => ne ((cls3_eq (arm_grid _ _ _ _)).mp e),eq⟩)

/-- This is the geometric reader still needed internally. It contains
no reference to a test function on quotient tuples or a missed value. -/
def MarkedReader (M : Model.{u}) :=
  ∀ R, M.mem R (grid M) → (∀ k, DenseCode M (arr M R k)) → ∃ F, Triangle M (tests M R) F

theorem binary_from_reader (ad : AD M) (bank : MarkedReader M) :
    Binary M (X3 M) ∧ Unary M (X3 M) := by
  suffices b : Binary M (X3 M) from ⟨b,unary_of_binary M b⟩
  intro f _
  obtain ⟨z,R,hz,g,d,a⟩ := trigger ad f
  obtain ⟨F,t⟩ := bank R g d
  obtain ⟨B,h,e⟩ := binary_image t a
  exact ⟨B,z,h,hz,e⟩

end IU641.FO
