import ClassOrdinals16410
/-! Pair, union and relative power set in the constructed class. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
namespace IU16410.Construct
open ZFCModel Stage
variable {M : ZFCModel.{0}} {A B : M.obj}

theorem inL_pair (h : InL M A) (g : InL M B) : InL M (M.pair A B) := by
  have w : ∀ x, M.mem x (M.pair A B) → InL M x := by
    intro x m;rcases (M.laws.pair_spec _ _ _).mp m with rfl|rfl
    · exact h
    exact g
  refine class_set w (disj (.eq 0 1) (.eq 0 2)) (push A (fun _ => B)) ?_ ?_
  · rintro (_|_)
    · exact h
    exact g
  intro x _
  rw [M.laws.pair_spec];simp only [disj,sat,push];tauto

theorem inL_union (h : InL M A) : InL M (M.sUnion A) := by
  have w : ∀ x, M.mem x (M.sUnion A) → InL M x := by
    intro x m;obtain ⟨i,a,b⟩ := (M.laws.union_spec _ _).mp m
    exact inL_down (inL_down h a) b
  refine class_set w (ex (conj (.mem 0 2) (.mem 1 0))) (fun _ => A) (fun _ => h) ?_
  intro x _; rw [M.laws.union_spec,sat_ex]
  apply exists_congr
  intro i; rw [sat_conj]
  exact ⟨fun m => ⟨inL_down h m.1,m⟩,And.right⟩

def powL (M : ZFCModel.{0}) (A : M.obj) := sep M (M.power A) (InL M)
theorem powL_iff (M : ZFCModel.{0}) (A x) : M.mem x (powL M A) ↔ M.sub x A ∧ InL M x := by
  rw [powL,sep_iff (inL_df (DF.input M)),M.laws.power_spec]

theorem inL_power (h : InL M A) : InL M (powL M A) := by
  refine class_set (fun x m => ((powL_iff _ _ _).mp m).2)
    (.all (.imp (.mem 0 1) (.mem 0 2))) (fun _ => A) (fun _ => h) ?_
  intro x hx
  rw [powL_iff,and_iff_left hx]
  exact ⟨fun m y _ p => m _ p,fun m y p => m y (inL_down hx p) p⟩

abbrev Obj (M : ZFCModel.{0}) := {x : M.obj // InL M x}
def mem (M : ZFCModel.{0}) (x y : Obj M) := M.mem x.val y.val
def emptyL (M : ZFCModel.{0}) : Obj M := ⟨M.empty,inL_empty M⟩
def omegaL (M : ZFCModel.{0}) : Obj M := ⟨M.omega,inL_ordinal M.omega_ord⟩
def pairL (M : ZFCModel.{0}) (x y : Obj M) : Obj M := ⟨M.pair x y,inL_pair x.2 y.2⟩
def unionL (M : ZFCModel.{0}) (x : Obj M) : Obj M := ⟨M.sUnion x,inL_union x.2⟩
def powerL (M : ZFCModel.{0}) (x : Obj M) : Obj M := ⟨powL M x,inL_power x.2⟩
def sucL (M : ZFCModel.{0}) (x : Obj M) : Obj M :=
  unionL M (pairL M x (pairL M x x))

theorem obj_truth (p : Formula) (v : Nat → Obj M) :
    p.holds (mem M) v ↔ sat M (fun i => (v i).val) p := by
  induction p generalizing v with
  | eq i j => exact Subtype.ext_iff
  | mem _ _ => exact Iff.rfl
  | bot => exact Iff.rfl
  | imp _ _ r s => exact imp_congr (r v) (s v)
  | all p ih =>
    have e (x : Obj M) : (fun i => (push x v i).val)=push x.val (fun i => (v i).val) := by
      funext i;cases i <;> rfl
    rw [Formula.holds,sat]
    simp only [ih,e]
    exact ⟨fun h x u => h ⟨x,u⟩,fun h x => h _ x.property⟩

theorem obj_truth₂ (p : Formula) (v : Nat → Obj M) (x y : Obj M) :
    p.holds (mem M) (push y (push x v)) ↔
      sat M (push y.val (push x.val (fun i => (v i).val))) p := by
  rw [obj_truth]
  have z : (fun i => (push y (push x v) i).val)=
      push y.val (push x.val (fun i => (v i).val)) := by
    funext i;rcases i with (_|_|_) <;> rfl
  rw [z]
end IU16410.Construct
