import DefLevel16410
/-! First-order comprehension at a successor stage. Only the bound
variables require internal sequences. Free parameters are arbitrary. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
namespace IU16410.Construct
open ZFCModel Stage
variable {M : ZFCModel.{0}} {A s t x : M.obj}

theorem extend_seq (h : M.mem s (seq M A)) (w : M.mem x A) :
    ∃ t, M.mem t (seq M A) ∧ M.ev t M.empty=x ∧ shift M s t := by
  obtain ⟨r,d⟩ := M.defineRel M.omega A (fun n z =>
    (n=M.empty ∧ z=x) ∨ ∃ m, M.mem m M.omega ∧ n=M.succ m ∧ z=M.ev s m) (by stage16410)
  have u := (seq_iff M A s).mp h
  obtain ⟨f,m,v⟩ := select d (by
    intro n hn
    rcases M.pred n hn with e|⟨j,a,b⟩
    · exact ⟨x,w,.inl ⟨e,rfl⟩⟩
    exact ⟨_,ev_mem u a,.inr ⟨_,a,b,rfl⟩⟩)
  refine ⟨f,(seq_iff M A f).mpr m,?_,?_⟩
  · rw [ev_map m M.laws.infinity.1.1]
    rcases v _ M.laws.infinity.1.1 with ⟨_,e⟩|⟨j,_,a,_⟩
    · exact e
    exact (M.succ_ne _ a.symm).elim
  intro i hi
  rw [ev_map m (M.laws.infinity.1.2 _ hi)]
  rcases v _ (M.laws.infinity.1.2 _ hi) with ⟨e,_⟩|⟨j,hj,e,l⟩
  · exact (M.succ_ne _ e).elim
  have d := M.succ_inj hi hj e; subst j
  exact l

open Classical in
def inc (M : ZFCModel.{0}) (u : M.obj) :=
  if part M true u=M.empty then var M (M.succ (part M false u)) else u

theorem inc_ok (w : M.mem x (terms M A)) : M.mem (inc M x) (terms M A) ∧
    ∀ s t, shift M s t → val M t (inc M x)=val M s x := by
  rcases (terms_iff M A x).mp w with ⟨n,h,rfl⟩|⟨y,h,rfl⟩
  · have e : inc M (M.ordered M.empty n)=var M (M.succ n) := by simp [inc,part_ok]
    rw [e]
    refine ⟨var_mem _ (M.laws.infinity.1.2 _ h),fun s t b => ?_⟩
    change val M t (var M (M.succ n))=val M s (var M n)
    rw [val_var,val_var,b n h]
  have u : M.one ≠ M.empty := M.succ_ne _
  have e : inc M (M.ordered M.one y)=M.ordered M.one y := by simp [inc,part_ok,u]
  rw [e]; exact ⟨par_mem h,fun s t _ => (val_par M t y).trans (val_par M s y).symm⟩

def relHolds (M : ZFCModel.{0}) (A : M.obj) (e : Nat → M.obj) : Formula → Prop
  | .eq i j => e i = e j
  | .mem i j => M.mem (e i) (e j)
  | .bot => False
  | .imp p q => relHolds M A e p → relHolds M A e q
  | .all p => ∀ x, M.mem x A → relHolds M A (push x e) p

theorem cylinder (p : Formula) (σ : Nat → M.obj) (h : ∀ i, M.mem (σ i) (terms M A)) :
    ∃ R, M.mem R (alg M A (seq M A)) ∧ ∀ s, M.mem s (seq M A) →
      (M.mem s R ↔ relHolds M A (fun n => val M s (σ n)) p) := by
  induction p generalizing σ with
  | eq i j =>
    exact ⟨_,atom_mem _ true (h i) (h j),fun s w =>
      ((atom_iff _ true _ _ _ s).trans (and_iff_right w))⟩
  | mem i j =>
    exact ⟨_,atom_mem _ false (h i) (h j),fun s w =>
      ((atom_iff _ false _ _ _ s).trans (and_iff_right w))⟩
  | bot => exact ⟨_,empty_mem _ _ _,fun s _ =>
      ⟨fun b => (M.laws.empty_spec s b).elim,fun b => False.elim b⟩⟩
  | imp p q a b =>
    obtain ⟨U,m,r⟩ := a σ h
    obtain ⟨V,n,t⟩ := b σ h
    refine ⟨_,imp_mem m n,fun s w => ?_⟩
    rw [imp_iff,and_iff_right w,r s w,t s w,relHolds]
  | all p ih =>
    let τ := push (var M M.empty) (fun i => inc M (σ i))
    have a : ∀ i, M.mem (τ i) (terms M A) := by
      rintro (_|i)
      · exact var_mem _ M.laws.infinity.1.1
      exact (inc_ok (h i)).1
    obtain ⟨R,m,r⟩ := ih τ a
    refine ⟨_,quant_mem m,fun s w => ?_⟩
    have eq (t) (u : shift M s t) :
        (fun i => val M t (τ i))=push (M.ev t M.empty) (fun i => val M s (σ i)) := by
      funext i
      cases i with
      | zero => exact val_var M _ _
      | succ j => exact (inc_ok (h j)).2 s t u
    rw [quant_iff,and_iff_right w,relHolds]
    constructor
    · intro x y hy
      obtain ⟨t,b,l,q⟩ := extend_seq w hy
      have z := (r t b).mp (x t b q)
      rw [eq t q,l] at z
      exact z
    intro u t ht l
    rw [r t ht,eq t l]
    exact u _ (ev_mem ((seq_iff M _ _).mp ht) M.laws.infinity.1.1)

theorem relative_comprehension (p : Formula) (v : Nat → M.obj) (h : ∀ i, M.mem (v i) A) :
    ∃ R, M.mem R (nextLevel M A) ∧ ∀ x,
      (M.mem x R ↔ M.mem x A ∧ relHolds M A (push x v) p) := by
  let σ := push (var M M.empty) (fun i => par M (v i))
  have a : ∀ i, M.mem (σ i) (terms M A) := by
    rintro (_|i)
    · exact var_mem _ M.laws.infinity.1.1
    exact par_mem (h i)
  obtain ⟨R,m,r⟩ := cylinder p σ a
  refine ⟨_,plot_mem m,fun x => ?_⟩
  have eq (s) (u : M.ev s M.empty=x) : (fun i => val M s (σ i))=push x v := by
    funext i
    cases i with
    | zero => exact (val_var M _ _).trans u
    | succ j => exact val_par M _ _
  rw [plot_iff]
  apply and_congr_right; intro hx
  constructor
  · rintro ⟨s,w,l,b⟩; rw [←eq s l]; exact (r s w).mp b
  intro u
  obtain ⟨s,w,l⟩ := simple hx
  refine ⟨s,w,l,?_⟩
  rw [r s w,eq s l];exact u
end IU16410.Construct
