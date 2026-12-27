import MatchNarrow

/-! The stake arithmetic uses ordinals of the model, including at every
internally finite depth. Subtype notation only abbreviates membership in omega. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section

def stakeLe (a b : BN M) := M.Sub a.val b.val
def stakeLt (a b : BN M) := M.E a.val b.val

def stakeAdd (a b : BN M) : BN M :=
  ⟨(h.add_total a.property b.property).choose,
   (h.add_total a.property b.property).choose_spec.1⟩

local infixl:65 " ⊞ " => h.stakeAdd
local infix:50 " ≼ " => stakeLe
local infix:50 " ≺ " => stakeLt
local notation "Z" => h.bz
local notation "S" => h.bs
variable {a b c d i j k : BN M}

theorem st_trace (a b : BN M) : M.AddTrace a.val b.val (a ⊞ b).val :=
  (h.add_total a.property b.property).choose_spec.2.1

theorem st_val {v : V} (a b : BN M) (tr : M.AddTrace a.val b.val v) :
    v = (a ⊞ b).val := (h.add_total a.property b.property).choose_spec.2.2 _ tr

@[simp] theorem st_zero (a : BN M) : a ⊞ Z = a :=
  Subtype.ext (h.st_val a Z (h.add_peano a.property).1).symm

@[simp] theorem st_succ (a b : BN M) : a ⊞ S b = S (a ⊞ b) :=
  Subtype.ext (h.st_val a (S b) ((h.add_peano a.property).2 _ _ b.property (h.st_trace a b))).symm

theorem st_ind (P : BN M → Prop) (p : V → Prop) (fo : M.FO p)
    (e : ∀ n : BN M, p n.val ↔ P n) (base : P Z)
    (step : ∀ n, P n → P (S n)) (n : BN M) : P n := by
  apply (e n).mp
  exact h.nat_ind p fo ((e Z).mpr base)
    (fun i hi ih => (e (S ⟨i,hi⟩)).mpr (step _ ((e ⟨i,hi⟩).mp ih))) n.property

@[simp] theorem st_zadd (a : BN M) : Z ⊞ a = a := by
  refine h.st_ind (fun n => Z ⊞ n = n) (fun n => M.AddTrace M.zero n n)
    (by unfold AddTrace; zf_form) ?_ (h.st_zero _) (fun n ih => by rw [h.st_succ,ih]) a
  intro n
  exact ⟨fun t => Subtype.ext (h.st_val Z n t).symm,
    fun u => by have t := h.st_trace Z n; rw [u] at t; exact t⟩

@[simp] theorem st_sadd (a b : BN M) : S a ⊞ b = S (a ⊞ b) := by
  let p := fun n => ∃ k, M.AddTrace a.val n k ∧ M.AddTrace (M.succ a.val) n (M.succ k)
  refine h.st_ind (fun n => S a ⊞ n = S (a ⊞ n)) p (by unfold p AddTrace; zf_form)
    ?_ (by simp) (fun n ih => by rw [h.st_succ,h.st_succ,ih]) b
  intro n
  constructor
  · rintro ⟨k,e,t⟩
    obtain rfl := h.st_val a n e
    exact Subtype.ext (h.st_val (S a) n t).symm
  · intro eq
    exact ⟨_,h.st_trace a n,show M.AddTrace _ _ (S (a ⊞ n)).val by
      rw [← eq]; exact h.st_trace (S a) n⟩

theorem st_comm (a b : BN M) : a ⊞ b = b ⊞ a := by
  let p := fun n => ∃ k, M.AddTrace a.val n k ∧ M.AddTrace n a.val k
  refine h.st_ind (fun n => a ⊞ n = n ⊞ a) p (by unfold p AddTrace; zf_form)
    ?_ (by simp) (fun n ih => by rw [h.st_succ,h.st_sadd,ih]) b
  intro n
  constructor
  · rintro ⟨_,e,t⟩
    exact Subtype.ext ((h.st_val a n e).symm.trans (h.st_val n a t))
  · intro eq
    exact ⟨_,h.st_trace a n,by rw [eq]; exact h.st_trace _ _⟩

theorem st_assoc (a b c : BN M) : a ⊞ b ⊞ c = a ⊞ (b ⊞ c) := by
  let p := fun n => ∃ j k, M.AddTrace b.val n j ∧ M.AddTrace a.val j k ∧
    M.AddTrace (a ⊞ b).val n k
  refine h.st_ind (fun n => a ⊞ b ⊞ n = a ⊞ (b ⊞ n)) p (by unfold p AddTrace; zf_form)
    ?_ (by simp) (fun n ih => by rw [h.st_succ,h.st_succ,h.st_succ,ih]) c
  intro n
  constructor
  · rintro ⟨_,_,e,f,t⟩
    obtain rfl := h.st_val b n e
    exact Subtype.ext ((h.st_val (a ⊞ b) n t).symm.trans (h.st_val a (b ⊞ n) f))
  · intro eq
    exact ⟨_,_,h.st_trace b n,h.st_trace a (b ⊞ n),by rw [← eq]; exact h.st_trace _ _⟩

theorem st_swap (a b c d : BN M) : a ⊞ b ⊞ (c ⊞ d) = a ⊞ c ⊞ (b ⊞ d) := by
  rw [← h.st_assoc, h.st_assoc a b c,h.st_comm b c,← h.st_assoc a c b,h.st_assoc _ b d]

include h
theorem st_le (ab : a ≺ b) : a ≼ b := (h.nat_props b.property).2 _ ab

omit h in
theorem st_trans (ab : a ≼ b) (bc : b ≼ c) : a ≼ c :=
  fun _ i => bc _ (ab _ i)

theorem st_antisymm (ab : a ≼ b) (ba : b ≼ a) : a = b :=
  Subtype.ext (h.ext fun t => ⟨ab t,ba t⟩)

theorem st_lt_or (a b : BN M) : a ≺ b ∨ b ≼ a := by
  rcases h.compare_nat a.property b.property with u|v
  · exact .inl u
  · rcases h.succ.mp v with u|u
    · exact .inr (h.st_le (a:=b) (b:=a) u)
    · obtain rfl : b = a := Subtype.ext u
      exact .inr (fun _ i => i)

theorem st_not (ab : a ≺ b) (ba : b ≼ a) : False := h.nonmem_self (ba _ ab)

theorem st_sle : S a ≼ b ↔ a ≺ b :=
  ⟨fun d => d _ h.ord_next,fun d => h.restrict_succ b.property d⟩

theorem st_lts : a ≺ S b ↔ a ≼ b := by
  constructor
  · intro t
    rcases h.succ.mp t with t|t
    · exact h.st_le (a:=a) (b:=b) t
    · obtain rfl : a = b := Subtype.ext t
      exact fun _ u => u
  · intro e
    exact (h.st_lt_or a (S b)).resolve_right fun w => h.st_not (a:=b) (b:=S b) h.ord_next
      (st_trans w e)

theorem st_ss : S a ≼ S b ↔ a ≼ b := h.st_sle.trans h.st_lts

theorem st_zle (a : BN M) : Z ≼ a := fun _ e => (h.empty e).elim

theorem st_mono (c : BN M) : a ⊞ c ≼ b ⊞ c ↔ a ≼ b := by
  let p := fun n => ∀ j k, M.AddTrace a.val n j → M.AddTrace b.val n k →
    (M.Sub j k ↔ M.Sub a.val b.val)
  refine h.st_ind (fun n => a ⊞ n ≼ b ⊞ n ↔ a ≼ b) p (by unfold p AddTrace Sub; zf_form)
    ?_ (by simp) (fun n ih => by rw [h.st_succ,h.st_succ,h.st_ss,ih]) c
  intro n
  exact ⟨fun e => e _ _ (h.st_trace a n) (h.st_trace b n),fun e _ _ u v => by
    rw [h.st_val a n u,h.st_val b n v]; exact e⟩

theorem st_left (c : BN M) : c ⊞ a ≼ c ⊞ b ↔ a ≼ b := by
  rw [h.st_comm c a,h.st_comm c b,h.st_mono]

theorem st_add_le (x : a ≼ b) (y : c ≼ d) : a ⊞ c ≼ b ⊞ d :=
  st_trans ((h.st_mono _).mpr x) ((h.st_left _).mpr y)

theorem st_cancel (eq : c ⊞ a = c ⊞ b) : a = b :=
  h.st_antisymm ((h.st_left c).mp (by rw [eq]; exact fun _ u => u))
    ((h.st_left c).mp (by rw [eq]; exact fun _ u => u))

theorem st_grow (a b : BN M) : a ≼ a ⊞ b := by
  simpa only [h.st_zero] using (h.st_left a).mpr (h.st_zle b)

theorem st_diff (ab : a ≼ b) : ∃ d, a ⊞ d = b := by
  let p := fun n => M.Sub a.val n → ∃ j, M.E j M.N ∧ M.AddTrace a.val j n
  refine h.st_ind (fun n => a ≼ n → ∃ d, a ⊞ d = n) p (by unfold p AddTrace Sub; zf_form)
    ?_ (fun e => ⟨Z,(h.st_zero _).trans (h.st_antisymm e (h.st_zle _))⟩) ?_ b ab
  · intro n
    constructor
    · intro u e
      obtain ⟨j,hj,t⟩ := u e
      exact ⟨⟨j,hj⟩,Subtype.ext (h.st_val a ⟨j,hj⟩ t).symm⟩
    · intro u e
      obtain ⟨j,rfl⟩ := u e
      exact ⟨j.val,j.property,h.st_trace _ _⟩
  · intro n ih le
    rcases h.st_lt_or n a with e|e
    · exact ⟨Z,(h.st_zero _).trans (h.st_antisymm le (h.st_sle.mpr e))⟩
    obtain ⟨j,ej⟩ := ih e
    exact ⟨S j, by rw [h.st_succ,ej]⟩

end
end IU872.ZF.Ops.Model

