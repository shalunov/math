import Reflection16410
/-! Class comprehension for bounded sets in L, with arbitrary external
assignments of constructible parameters. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
namespace IU16410.Construct
open ZFCModel Stage
variable {M : ZFCModel.{0}} {A B : M.obj}

def conj (p q : Formula) := Formula.imp (.imp p (.imp q .bot)) .bot
def ex (p : Formula) := Formula.imp (.all (.imp p .bot)) .bot

theorem sat_conj (M : ZFCModel.{0}) (v p q) :
    sat M v (conj p q) ↔ sat M v p ∧ sat M v q := by
  simp only [conj,sat]; tauto

theorem sat_ex (M : ZFCModel.{0}) (v p) :
    sat M v (ex p) ↔ ∃ x, InL M x ∧ sat M (push x v) p := by
  simp only [ex,sat,imp_false,not_forall,not_not,exists_prop]

def ren (f : Nat → Nat) : Formula → Formula
  | .eq i j => .eq (f i) (f j)
  | .mem i j => .mem (f i) (f j)
  | .bot => .bot
  | .imp p q => .imp (ren f p) (ren f q)
  | .all p => .all (ren (push 0 (fun i => f i+1)) p)

theorem sat_ren (p : Formula) (f : Nat → Nat) (v : Nat → M.obj) :
    sat M v (ren f p) ↔ sat M (fun i => v (f i)) p := by
  induction p generalizing v f with
  | imp _ _ h k => exact imp_congr (h _ _) (k _ _)
  | all p ih =>
    rw [ren,sat,sat]
    refine forall_congr' fun x => imp_congr Iff.rfl ((ih _ _).trans ?_)
    have eq : (fun i => push x v (push 0 (fun j => f j+1) i))=push x (fun i => v (f i)) := by
      funext i;cases i <;> rfl
    rw [eq]
  | _ => exact Iff.rfl

theorem finite_bound (a : M.Ordinal A) (v : Nat → M.obj) (h : ∀ i, InL M (v i)) (n : Nat) :
    ∃ j, M.Ordinal j ∧ M.sub A j ∧ ∀ i, i≤n → M.mem (v i) (L M j) := by
  induction n with
  | zero =>
    obtain ⟨i,w,r⟩ := h 0
    obtain ⟨j,m,t,l⟩ := larger a w
    refine ⟨j,m,t,fun i hi => ?_⟩
    rw [Nat.eq_zero_of_le_zero hi];exact L_subset w m l _ r
  | succ n ih =>
    obtain ⟨i,u,p,q⟩ := ih
    obtain ⟨k,w,r⟩ := h (n+1)
    obtain ⟨j,m,t,l⟩ := larger u w
    refine ⟨j,m,fun _ z => t _ (p _ z),fun i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le hi with rfl|z
    · exact L_subset w m l _ r
    exact L_subset u m t _ (q i (Nat.le_of_lt_succ z))

theorem class_set (h : ∀ x, M.mem x B → InL M x) (p : Formula)
    (v : Nat → M.obj) (u : ∀ i, InL M (v i))
    (d : ∀ x, InL M x → (M.mem x B ↔ sat M (push x v) p)) : InL M B := by
  obtain ⟨i,o,s⟩ := inL_bound h
  obtain ⟨j,r,b,m⟩ := finite_bound o v u (width p)
  obtain ⟨k,t,l,f⟩ := reflection r p
  let w := fun n => if n≤width p then v n else v 0
  have y (n) : M.mem (w n) (L M k) := by
    apply L_subset r t l; unfold w; split
    · exact m _ (by assumption)
    exact m _ (Nat.zero_le _)
  obtain ⟨Z,e,g⟩ := L_comprehension t p w y
  have eq : B=Z := by
    apply M.laws.ext
    intro x
    rw [g]
    have bd (q : M.mem x B) : M.mem x (L M k) := L_subset r t l _ (L_subset o r b _ (s _ q))
    have rel (q : M.mem x (L M k)) : M.mem x B ↔ relHolds M (L M k) (push x w) p := by
      rw [d x ⟨k,t,q⟩,f _ (by rintro (_|n); exact q;exact y n)]
      apply support
      rintro (_|n) hn
      · rfl
      exact (ite_eq_left (Nat.le_of_lt (lt_trans (Nat.lt_succ_self n) hn))).symm
    exact ⟨fun q => ⟨bd q,(rel (bd q)).mp q⟩,fun q => (rel q.1).mpr q.2⟩
  exact ⟨_,successor_ord t,eq.symm ▸ e⟩

def tailParam (v : Nat → M.obj) (a : M.obj) (p : Formula) (i : Nat) :=
  if i<width p then v i else a

theorem tail_ok {v : Nat → M.obj} (h : ∀ i, InL M (v i)) (u : InL M A)
    (p : Formula) (i) : InL M (tailParam v A p i) := by
  unfold tailParam;split
  · exact h _
  exact u

theorem class_separation (h : InL M A) (p : Formula) (v : Nat → M.obj) (u : ∀ i, InL M (v i)) :
    ∃ B, InL M B ∧ ∀ x, M.mem x B ↔ M.mem x A ∧ sat M (push x v) p := by
  obtain ⟨B,e⟩ := M.defineSet A (fun x => sat M (push x v) p) (by
    apply sat_df p (e := fun x => push x v)
    rintro (_|i)
    · exact DF.input M
    exact DF.const _ _)
  refine ⟨B,?_,e⟩
  apply class_set (fun _ m => inL_down h ((e _).mp m).1)
    (conj (.mem 0 (width p+1)) p) _ (tail_ok u h p)
  intro x _
  rw [e,sat_conj,sat]
  refine and_congr ?_ (support p _ _ ?_)
  · simp [push,tailParam]
  rintro (_|n) hn
  · rfl
  exact (ite_eq_left (lt_trans (Nat.lt_succ_self n) hn)).symm

theorem class_replacement (h : InL M A) (p : Formula) (v : Nat → M.obj)
    (u : ∀ i, InL M (v i)) (single : ∀ x, M.mem x A →
      ∃! y, InL M y ∧ sat M (push y (push x v)) p) :
    ∃ B, InL M B ∧ ∀ y, M.mem y B ↔
      InL M y ∧ ∃ x, M.mem x A ∧ sat M (push y (push x v)) p := by
  obtain ⟨B,e⟩ := replace (A := A) (fun x y => InL M y ∧ sat M (push y (push x v)) p) (by
    apply DP.both (inL_df (DF.here _))
    apply sat_df p (C := bindC (bindC (singleC M))) (e := fun z => push z.2 (push z.1.2 v))
    rintro (_|_|i)
    · exact DF.here _
    · exact DF.here1
    exact DF.const _ _) single
  have b (y) : M.mem y B ↔ InL M y ∧ ∃ x, M.mem x A ∧ sat M (push y (push x v)) p := by
    rw [e]; constructor
    · rintro ⟨x,a,m,t⟩; exact ⟨m,x,a,t⟩
    rintro ⟨m,x,a,t⟩; exact ⟨x,a,m,t⟩
  refine ⟨B,?_,b⟩
  let flip := push 1 (push 0 (fun i => i+2))
  apply class_set (fun _ m => ((b _).mp m).1)
    (ex (conj (.mem 0 (width p+2)) (ren flip p))) _ (tail_ok u h p)
  intro y hy
  rw [b,and_iff_right hy,sat_ex]
  apply exists_congr;intro x
  rw [sat_conj,sat,sat_ren]
  have eq : sat M (push y (push x v)) p ↔
      sat M (fun i => push x (push y (tailParam v A p)) (flip i)) p := by
    apply support
    rintro (_|_|n) hn
    · rfl
    · rfl
    exact (ite_eq_left (lt_trans (Nat.lt_succ_self n) (lt_trans (Nat.lt_succ_self _) hn))).symm
  rw [←eq]
  simp only [push,tailParam,lt_self_iff_false,ite_false]
  exact ⟨fun m => ⟨inL_down h m.1,m⟩,And.right⟩
end IU16410.Construct
