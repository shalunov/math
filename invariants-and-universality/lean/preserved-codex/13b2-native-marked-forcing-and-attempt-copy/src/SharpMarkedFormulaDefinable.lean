import SharpMarkedOwnParameter
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

inductive SharpArg where
  | slot (index : Nat)
  | graph (index valueIndex : Nat)

def SharpArg.shift (b : SharpArg) : SharpArg :=
  match b with
  | .slot i => .slot (i+1)
  | .graph i j => .graph (i+1) j

def SharpArg.read (V : ZFCModel.{0}) (s : Nat → V.obj) (b : SharpArg) (x : V.obj) : Prop :=
  match b with
  | .slot i => x = s i
  | .graph i j => V.atPair (s i) (sharpTag V j) x

theorem sharp_arg_shift_read (s : Nat → V.obj) (x y : V.obj) (b : SharpArg) :
    b.shift.read V (push x s) y ↔ b.read V s y := by cases b <;> rfl

theorem sharp_tag_value_def (V : ZFCModel.{0}) (i n : Nat) :
    V.D (fun s => s i = sharpTag V n) := by
  induction n generalizing i with
  | zero =>
    have d : V.D (fun s => ∀ y, ¬ V.mem y (s i)) := D.every ((D.atom V 0 (i+1)).neg)
    exact D.congr d (fun s => ⟨fun h => V.laws.ext _ _ fun y =>
      ⟨fun p => (h y p).elim,fun p => (V.laws.empty_spec _ p).elim⟩,
      fun e y p => V.laws.empty_spec y ((show s i = V.empty from e) ▸ p)⟩)
  | succ n ih =>
    have d : V.D (fun s => ∃ y, y = sharpTag V n ∧ s i = V.succ y) :=
      D.some ((ih 0).both (D.succEq V (i+1) 0))
    exact D.congr d (fun s => ⟨fun ⟨y,e,h⟩ => by subst y; exact h,fun h => ⟨_,rfl,h⟩⟩)

theorem sharp_arg_read_def (V : ZFCModel.{0}) (b : SharpArg) (i : Nat) :
    V.D (fun s => b.read V s (s i)) := by
  cases b with
  | slot j => exact D.equal V i j
  | graph j n =>
    have d : V.D (fun s => ∃ e, e = sharpTag V n ∧ V.atPair (s j) e (s i)) :=
      D.some ((sharp_tag_value_def V 0 n).both (D.atPair V (j+1) 0 (i+1)))
    exact D.congr d (fun s => ⟨fun ⟨y,e,h⟩ => by subst y; exact h,fun h => ⟨_,rfl,h⟩⟩)

def sharpDefSat (V : ZFCModel.{0}) (par : Nat) (args : Nat → SharpArg)
    (s : Nat → V.obj) : Formula → Prop
  | .eq i j => ∃ x y, (args i).read V s x ∧ (args j).read V s y ∧ x = y
  | .mem i j => ∃ x y, (args i).read V s x ∧ (args j).read V s y ∧ V.mem x y
  | .bot => False
  | .imp p q => sharpDefSat V par args s p → sharpDefSat V par args s q
  | .all p => ∀ x, sharpPackedConstructible V (s par) x →
      sharpDefSat V (par+1) (push (.slot 0) (fun n => (args n).shift)) (push x s) p

theorem sharp_def_sat_def (V : ZFCModel.{0}) (par : Nat) (args : Nat → SharpArg) (f : Formula) :
    V.D (fun s => sharpDefSat V par args s f) := by
  induction f generalizing par args with
  | eq i j =>
    apply D.some
    apply D.some
    apply D.congr ((sharp_arg_read_def V (args i).shift.shift 1).both
      ((sharp_arg_read_def V (args j).shift.shift 0).both (D.equal V 1 0)))
    intro s
    have eqi : (args i).shift.shift.read V s (s 1) ↔
        (args i).read V (fun n => s (n+1+1)) (s 1) := by cases args i <;> rfl
    have eqj : (args j).shift.shift.read V s (s 0) ↔
        (args j).read V (fun n => s (n+1+1)) (s 0) := by cases args j <;> rfl
    exact eqi.and (eqj.and Iff.rfl)
  | mem i j =>
    apply D.some
    apply D.some
    apply D.congr ((sharp_arg_read_def V (args i).shift.shift 1).both
      ((sharp_arg_read_def V (args j).shift.shift 0).both (D.atom V 1 0)))
    intro s
    have eqi : (args i).shift.shift.read V s (s 1) ↔
        (args i).read V (fun n => s (n+1+1)) (s 1) := by cases args i <;> rfl
    have eqj : (args j).shift.shift.read V s (s 0) ↔
        (args j).read V (fun n => s (n+1+1)) (s 0) := by cases args j <;> rfl
    exact eqi.and (eqj.and Iff.rfl)
  | bot => exact ⟨.bot,fun _ => Iff.rfl⟩
  | imp p q hp hq => exact (hp _ _).imp (hq _ _)
  | all p hp =>
    apply D.every
    apply D.congr ((sharp_packed_constructible_definable V (par+1) 0).imp (hp _ _))
    intro s
    have eq : push (s 0) (fun i => s (i+1)) = s := by funext i; cases i <;> rfl
    rw [eq]

theorem sharp_def_sat_agrees (V : ZFCModel.{0}) (par : Nat) (args : Nat → SharpArg)
    (s asgn : Nat → V.obj)
    (matchArgs : ∀ n x, (args n).read V s x ↔ x = asgn n) (f : Formula) :
    sharpDefSat V par args s f ↔ sharpClassSat V.mem (sharpPackedConstructible V (s par)) asgn f := by
  induction f generalizing par args s asgn with
  | eq i j =>
    simp only [sharpDefSat,sharpClassSat,matchArgs]
    exact ⟨fun ⟨x,y,ex,ey,e⟩ => by subst x y; exact e,fun e => ⟨_,_,rfl,rfl,e⟩⟩
  | mem i j =>
    simp only [sharpDefSat,sharpClassSat,matchArgs]
    exact ⟨fun ⟨x,y,ex,ey,e⟩ => by subst x y; exact e,fun e => ⟨_,_,rfl,rfl,e⟩⟩
  | bot => rfl
  | imp p q hp hq => exact imp_congr (hp _ _ _ _ matchArgs) (hq _ _ _ _ matchArgs)
  | all p hp =>
    have moved (x : V.obj) (n : Nat) (y : V.obj) :
        (push (.slot 0) (fun n => (args n).shift) n).read V (push x s) y ↔ y = push x asgn n := by
      cases n with
      | zero => rfl
      | succ i => exact (sharp_arg_shift_read s x y (args i)).trans (matchArgs _ _)
    exact forall_congr' (fun x => imp_congr Iff.rfl (hp _ _ _ _ (moved x)))

theorem sharp_coded_witness_formula_def (V : ZFCModel.{0}) (p g x : Nat) (f : Formula) :
    V.D (fun s => sharpDefSat V p (push (.slot x) (fun n => .graph g n)) s f) :=
  sharp_def_sat_def V p _ f

theorem sharp_coded_witness_formula_agrees (V : ZFCModel.{0}) {U g p x : V.obj}
    (gm : V.Map g V.omega U) (f : Formula) :
    sharpDefSat V 2 (push (.slot 0) (fun n => .graph 1 n)) (push x (push g (V.env p))) f ↔
      sharpClassSat V.mem (sharpPackedConstructible V p) (push x (sharpExternalEnv V g)) f := by
  apply sharp_def_sat_agrees
  intro n y
  cases n with
  | zero => rfl
  | succ i =>
    change V.atPair g (sharpTag V i) y ↔ y = V.app g (sharpTag V i)
    exact ⟨fun h => (map_at gm h).symm,fun e => e.symm ▸ (gm.2 _ (sharp_tag_natural V i)).2⟩
end IU13B2.Dyadic.InternalTree.Loom
