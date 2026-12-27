import DefClosure16410
/-! Atomic relations with parameters and the two formula constructors
on internal assignments. This uses the same de Bruijn convention as Formula. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
namespace IU16410.Construct
open ZFCModel Stage
variable {M : ZFCModel.{0}} {X : Type} {C : M.Ctx X}
  {a b c : X → M.obj} {A S k : M.obj}

def seq (M : ZFCModel.{0}) (A : M.obj) := collect M fun z => M.Map z M.omega A
theorem seq_iff (M : ZFCModel.{0}) (A z) : M.mem z (seq M A) ↔ M.Map z M.omega A :=
  collect_iff (M.map_space _ _) z
theorem seq_df (u : DF C a) : DF C (fun x => seq M (a x)) :=
  collect_df (fun x z => M.Map z M.omega (a x))
    (DP.graph (DF.here _) (DF.const _ _) u.up) (fun _ => M.map_space _ _)

def terms (M : ZFCModel.{0}) (A : M.obj) :=
  collect M fun z => (∃ n, M.mem n M.omega ∧ z=M.ordered M.empty n) ∨
    ∃ t, M.mem t A ∧ z=M.ordered M.one t

theorem terms_iff (M : ZFCModel.{0}) (A z) :
    M.mem z (terms M A) ↔ (∃ n, M.mem n M.omega ∧ z=M.ordered M.empty n) ∨
      ∃ t, M.mem t A ∧ z=M.ordered M.one t :=
  collect_iff (mk_tags M M.omega A) z

theorem terms_df (u : DF C a) : DF C (fun x => terms M (a x)) := by
  apply collect_df (fun x z => (∃ n, M.mem n M.omega ∧ z=M.ordered M.empty n) ∨
      ∃ t, M.mem t (a x) ∧ z=M.ordered M.one t) _ (fun _ => mk_tags M _ _)
  have w := u.up.up
  stage16410

theorem terms_bound (h : M.InfiniteCard k) (u : M.AtMost A k) : M.AtMost (terms M A) k := by
  obtain ⟨P,p⟩ := M.cartesian M.two (join M M.omega A)
  have m : M.AtMost M.two k := sub_bound (fun _ a => inf_sub h _
    (M.omega_ord.1 _ (M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1)) _ a))
  refine ZFCModel.trans (sub_bound ?_) (product_low p h m (join_bound h (sub_bound (inf_sub h)) u))
  intro z hz
  apply (p _).mpr
  rcases (terms_iff M A z).mp hz with ⟨n,a,rfl⟩|⟨t,a,rfl⟩
  · exact ⟨_,_,(M.mem_succ _ _).mpr (.inl ((M.mem_succ _ _).mpr (.inr rfl))),
      (join_iff M _ _ _).mpr (.inl a),rfl⟩
  exact ⟨_,_,(M.mem_succ _ _).mpr (.inr rfl),(join_iff M _ _ _).mpr (.inr a),rfl⟩

open Classical in
def val (M : ZFCModel.{0}) (s x : M.obj) :=
  if part M true x=M.empty then M.ev s (part M false x) else part M false x

theorem val_df (u : DF C a) (v : DF C b) : DF C (fun x => val M (a x) (b x)) := by
  apply DF.graph
  have m := (part_df true v).up
  have n := (part_df false v).up
  have l := u.up
  have e : DP (bindC C) (fun z =>
      (part M true (b z.1)=M.empty ∧ z.2=M.ev (a z.1) (part M false (b z.1))) ∨
      (¬part M true (b z.1)=M.empty ∧ z.2=part M false (b z.1))) := by stage16410
  apply e.congr
  intro z
  by_cases j : part M true (b z.1)=M.empty <;> simp [val,j]

def atom (M : ZFCModel.{0}) (b : Bool) (S u v : M.obj) :=
  sep M S fun s => if b then val M s u=val M s v else M.mem (val M s u) (val M s v)

theorem atom_iff (M : ZFCModel.{0}) (b : Bool) (S u v s) : M.mem s (atom M b S u v) ↔
    M.mem s S ∧ (if b then val M s u=val M s v else M.mem (val M s u) (val M s v)) := by
  apply sep_iff
  cases b
  · exact DP.mem (val_df (DF.input M) (DF.const _ _)) (val_df (DF.input M) (DF.const _ _))
  exact DP.eq (val_df (DF.input M) (DF.const _ _)) (val_df (DF.input M) (DF.const _ _))

theorem atom_df (w : Bool) (h : DF C a) (u : DF C b) (v : DF C c) :
    DF C (fun x => atom M w (a x) (b x) (c x)) := by
  apply sep_df h (fun x s => if w then val M s (b x)=val M s (c x)
    else M.mem (val M s (b x)) (val M s (c x)))
  · cases w
    · exact DP.mem (val_df (DF.here _) u.up) (val_df (DF.here _) v.up)
    exact DP.eq (val_df (DF.here _) u.up) (val_df (DF.here _) v.up)
  intro x
  cases w
  · exact DP.mem (val_df (DF.input M) (DF.const _ _)) (val_df (DF.input M) (DF.const _ _))
  exact DP.eq (val_df (DF.input M) (DF.const _ _)) (val_df (DF.input M) (DF.const _ _))

theorem atom_bin (w : Bool) (S : M.obj) : Bin M (atom M w S) :=
  fun u v => atom_df w (DF.const _ S) u v

def imp (M : ZFCModel.{0}) (S u v : M.obj) :=
  sep M S fun s => M.mem s u → M.mem s v
def shift (M : ZFCModel.{0}) (s t : M.obj) :=
  ∀ n, M.mem n M.omega → M.ev t (M.succ n)=M.ev s n
def quant (M : ZFCModel.{0}) (S u _v : M.obj) :=
  sep M S fun s => ∀ t, M.mem t S → shift M s t → M.mem t u

theorem imp_iff (M : ZFCModel.{0}) (S u v s) :
    M.mem s (imp M S u v) ↔ M.mem s S ∧ (M.mem s u → M.mem s v) :=
  sep_iff (by stage16410) _
theorem quant_iff (M : ZFCModel.{0}) (S u v s) :
    M.mem s (quant M S u v) ↔ M.mem s S ∧ (∀ t, M.mem t S → shift M s t → M.mem t u) :=
  sep_iff (by unfold shift;stage16410) _

theorem imp_df (s : DF C a) (u : DF C b) (v : DF C c) :
    DF C (fun x => imp M (a x) (b x) (c x)) :=
  sep_df s (fun x t => M.mem t (b x) → M.mem t (c x))
    ((DP.mem (DF.here _) u.up).imp (DP.mem (DF.here _) v.up)) (by intro;stage16410)

theorem quant_df (s : DF C a) (u : DF C b) (_v : DF C c) :
    DF C (fun x => quant M (a x) (b x) (c x)) := by
  have l := s.up.up
  have r := u.up.up
  apply sep_df s (fun x z => ∀ t, M.mem t (a x) → shift M z t → M.mem t (b x))
  · unfold shift;stage16410
  intro; unfold shift;stage16410

theorem imp_bin (M : ZFCModel.{0}) (S : M.obj) : Bin M (imp M S) :=
  fun u v => imp_df (DF.const _ S) u v
theorem quant_bin (M : ZFCModel.{0}) (S : M.obj) : Bin M (quant M S) :=
  fun u v => quant_df (DF.const _ S) u v
end IU16410.Construct
