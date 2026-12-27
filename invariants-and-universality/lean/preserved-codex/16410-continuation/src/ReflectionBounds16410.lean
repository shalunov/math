import OrdinalOrbit16410
/-! Simultaneous bounds on counterexamples for all subformulas.
The parameters of a formula are encoded by internal assignments. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
namespace IU16410.Construct
open ZFCModel Stage
variable {M : ZFCModel.{0}} {X : Type} {C : M.Ctx X}
  {a b : X → M.obj} {A B D : M.obj}

def sat (M : ZFCModel.{0}) (e : Nat → M.obj) : Formula → Prop
  | .eq i j => e i=e j
  | .mem i j => M.mem (e i) (e j)
  | .bot => False
  | .imp p q => sat M e p → sat M e q
  | .all p => ∀ x, InL M x → sat M (push x e) p

theorem sat_df (p : Formula) {e : X → Nat → M.obj}
    (h : ∀ i, DF C (fun z => e z i)) : DP C (fun z => sat M (e z) p) := by
  induction p generalizing X with
  | eq i j => exact DP.eq (h i) (h j)
  | mem i j => exact DP.mem (h i) (h j)
  | bot => exact ((DP.eq (h 0) (h 0)).neg.congr fun _ => ⟨fun n => n rfl,False.elim⟩)
  | imp p q u v => exact (u h).imp (v h)
  | all p ih =>
    simp only [sat]
    apply DP.every;apply DP.imp (inL_df (DF.here _))
    apply ih (C := bindC C) (e := fun z => push z.2 (e z.1))
    rintro (_|i)
    · exact DF.here _
    exact (h i).up

def idx (M : ZFCModel.{0}) : Nat → M.obj
  | 0 => M.empty
  | i+1 => M.succ (idx M i)
theorem idx_nat (M : ZFCModel.{0}) (i) : M.mem (idx M i) M.omega := by
  induction i with
  | zero => exact M.laws.infinity.1.1
  | succ _ h => exact M.laws.infinity.1.2 _ h
def read (M : ZFCModel.{0}) (s : M.obj) (i : Nat) := M.ev s (idx M i)
def fail (M : ZFCModel.{0}) (p : Formula) (s x : M.obj) :=
  ¬sat M (push x (read M s)) p
theorem fail_df (p : Formula) (u : DF C a) (v : DF C b) :
    DP C (fun z => fail M p (a z) (b z)) := by
  apply DP.neg
  apply sat_df p (e := fun z => push (b z) (read M (a z)))
  rintro (_|i)
  · exact v
  exact u.ev (DF.const _ _)

def bound (M : ZFCModel.{0}) (p : Formula) (s i : M.obj) :=
  (∃ x, InL M x ∧ fail M p s x) → ∃ x, M.mem x (L M i) ∧ fail M p s x

theorem bound_df (M : ZFCModel.{0}) (p : Formula) : Binary M (bound M p) := by
  intro X C a b u v
  unfold bound;apply DP.imp
  · apply DP.some; exact (inL_df (DF.here _)).both (fail_df _ u.up (DF.here _))
  apply DP.some;exact (DP.mem (DF.here _) (L_df v.up)).both (fail_df _ u.up (DF.here _))

theorem bound_exists (M : ZFCModel.{0}) (p : Formula) (s) :
    ∃ i, M.Ordinal i ∧ bound M p s i := by
  by_cases h : ∃ x, InL M x ∧ fail M p s x
  · obtain ⟨x,⟨i,m,w⟩,v⟩ := h
    exact ⟨i,m,fun _ => ⟨x,w,v⟩⟩
  exact ⟨_,M.omega_ord,fun w => (h w).elim⟩

theorem bound_mono {s : M.obj} {p : Formula} (h : M.Ordinal A) (g : M.Ordinal B)
    (m : M.sub A B) (u : bound M p s A) : bound M p s B := by
  intro w;obtain ⟨x,q,f⟩ := u w; exact ⟨x,L_subset h g m x q,f⟩

def bounds (M : ZFCModel.{0}) (a b : M.obj) : Formula → Prop
  | .all p => bounds M a b p ∧ ∀ s, M.mem s (seq M (L M a)) → bound M p s b
  | .imp p q => bounds M a b p ∧ bounds M a b q
  | _ => True

theorem bounds_df (M : ZFCModel.{0}) (p : Formula) : Binary M (fun i j => bounds M i j p) := by
  intro X C a b u v
  induction p with
  | all p ih =>
    simp only [bounds];apply DP.both ih;apply DP.every
    exact (DP.mem (DF.here _) (seq_df (L_df u.up))).imp (bound_df M p (DF.here _) v.up)
  | imp _ _ h g => exact h.both g
  | _ => exact (DP.eq u u).congr fun _ => ⟨fun _ => trivial,fun _ => rfl⟩

theorem bounds_mono (h : M.Ordinal A) (g : M.Ordinal B) (m : M.sub A B)
    (p : Formula) (u : bounds M D A p) : bounds M D B p := by
  induction p with
  | all p ih => exact ⟨ih u.1,fun _ w => bound_mono h g m (u.2 _ w)⟩
  | imp _ _ l r => exact ⟨l u.1,r u.2⟩
  | _ => trivial

theorem bounds_exist (M : ZFCModel.{0}) (A : M.obj) (p : Formula) :
    ∃ i, M.Ordinal i ∧ bounds M A i p := by
  induction p with
  | all p ih =>
    obtain ⟨i,h,u⟩ := ih
    obtain ⟨j,g,w⟩ := rank_bound (A := seq M (L M A)) (bound_df M p)
      (fun s _ => bound_exists M p s)
    obtain ⟨k,l,m,n⟩ := larger h g
    refine ⟨_,l,bounds_mono h l m _ u,fun s hs => ?_⟩
    obtain ⟨a,t,r,z⟩ := w s hs
    exact bound_mono t l (fun _ q => n _ (r _ q)) z
  | imp p q s t =>
    obtain ⟨i,h,u⟩ := s
    obtain ⟨j,g,w⟩ := t
    obtain ⟨k,l,m,n⟩ := larger h g
    exact ⟨_,l,bounds_mono h l m _ u,bounds_mono g l n _ w⟩
  | _ => exact ⟨_,M.omega_ord,trivial⟩

theorem bounds_orbit (h : M.Ordinal A) (p : Formula) :
    ∃ R, M.mem A R ∧ (∀ i, M.mem i R → M.Ordinal i) ∧
      ∀ i, M.mem i R → ∃ j, M.mem j R ∧ M.mem i j ∧ bounds M i j p := by
  let P := fun i j => M.mem i j ∧ bounds M i j p
  have d : Binary M P := fun u v => (DP.mem u v).both (bounds_df M p u v)
  have e (i) (o : M.Ordinal i) : ∃! j, Least M (P i) j := by
    apply least_ord (d (DF.const _ _) (DF.input _))
    obtain ⟨j,y,w⟩ := bounds_exist M i p
    obtain ⟨k,r,m,n⟩ := larger (successor_ord o) y
    exact ⟨k,r,m _ ((M.mem_succ _ _).mpr (.inr rfl)),bounds_mono y r n p w⟩
  obtain ⟨R,m,r,w⟩ := orbit (F := fun i => Least M (P i)) (fun u v => least_df d u v)
    h e (fun _ _ _ a => a.1)
  refine ⟨R,m,r,fun i hi => ?_⟩
  obtain ⟨j,u,b⟩ := w i hi; exact ⟨j,u,b.2.1⟩
end IU16410.Construct
