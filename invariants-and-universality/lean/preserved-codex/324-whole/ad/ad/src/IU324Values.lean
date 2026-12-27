import IU324Arithmetic
open IU16410 IU823FO Classical
open CE321 hiding space above
open IU322.Internal (hat space injection mem_hat mem_space roster_small roster_large)
noncomputable section
namespace IU324AD
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c x y z g F G J : M.obj} {f h : Γ → M.obj}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

/-- The standard numerals are used only to evaluate the six examples. -/
def num (M : Model.{u}) : ℕ → N M
  | 0 => 0
  | n+1 => S (num M n)

theorem num_inj (M : Model.{u}) : Function.Injective (num M) := by
  intro n
  induction n with
  | zero =>
    intro m e
    cases m with
    | zero => rfl
    | succ k => exact (sn _ e.symm).elim
  | succ n ih =>
    intro m e
    cases m with
    | zero => exact (sn _ e).elim
    | succ k => exact congrArg Nat.succ (ih (injS e))

theorem num_le (M : Model.{u}) {n m : ℕ} (h : n ≤ m) : num M n ≤ num M m := by
  induction h with
  | refl => exact refl _
  | step _ ih => exact ll ih (le_of_lt (next _))

theorem small_num {i : N M} {m : ℕ} (h : i ≤ num M m) : ∃ j ≤ m, i = num M j := by
  induction m with
  | zero => exact ⟨0,Nat.le_refl _,anti h (zle _)⟩
  | succ n ih =>
    rcases h with e|t
    · exact ⟨_,Nat.le_refl _,e⟩
    obtain ⟨j,hj,k⟩ := ih (ltS.mp t)
    exact ⟨j,Nat.le_succ_of_le hj,k⟩

theorem represent (s : Finset M.obj) : ∃ a, ∀ y, M.mem y a ↔ y ∈ s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨M.empty,fun y => iff_of_false (M.empty_spec _) (Finset.notMem_empty _)⟩
  | @insert x s _ ih =>
    obtain ⟨a,k⟩ := ih
    exact ⟨add M a x,fun y => by rw [mem_add,k,Finset.mem_insert,or_comm]⟩

def rep (M : Model.{u}) (s : Finset M.obj) := (represent (M:=M) s).choose

theorem rep_iff (s : Finset M.obj) (y : M.obj) : M.mem y (rep M s) ↔ y ∈ s :=
  (represent s).choose_spec y

theorem rep_inj (M : Model.{u}) : Function.Injective (rep M) := by
  intro a b e
  exact Finset.ext fun x => by rw [← rep_iff,← rep_iff,e]

theorem rep_sub (s t : Finset M.obj) : M.sub (rep M s) (rep M t) ↔ s ⊆ t :=
  ⟨fun h _ hx => (rep_iff _ _).mp (h _ ((rep_iff _ _).mpr hx)),
    fun h _ hx => (rep_iff _ _).mpr (h ((rep_iff _ _).mp hx))⟩

theorem represented_subset {s : Finset M.obj} (h : M.sub a (rep M s)) :
    ∃ t, t ⊆ s ∧ a = rep M t := by
  refine ⟨s.filter (fun x => M.mem x a),Finset.filter_subset _ _,M.ext _ _ fun x => ?_⟩
  rw [rep_iff,Finset.mem_filter]
  exact ⟨fun hx => ⟨(rep_iff _ _).mp (h _ hx),hx⟩,And.right⟩

theorem rep_size (s : Finset M.obj) : Size M (num M s.card).v (rep M s) := by
  induction s using Finset.induction_on with
  | empty =>
    have eq : rep M ∅ = M.empty := M.ext _ _ fun x =>
      iff_of_false (fun h => Finset.notMem_empty x ((rep_iff _ _).mp h)) (M.empty_spec _)
    rw [eq,Finset.card_empty]
    exact size_zero M
  | @insert x s hx ih =>
    have eq : rep M (insert x s) = add M (rep M s) x :=
      M.ext _ _ fun y => by rw [rep_iff,Finset.mem_insert,mem_add,rep_iff,or_comm]
    rw [eq,Finset.card_insert_of_notMem hx]
    exact ih.more (fun h => hx ((rep_iff _ _).mp h))

theorem rep_num (M : Model.{u}) (n : ℕ) :
    ∃ s : Finset M.obj, (num M n).v = rep M s ∧ s.card = n := by
  induction n with
  | zero =>
    exact ⟨∅,M.ext _ _ fun x => iff_of_false (M.empty_spec _)
      (fun h => Finset.notMem_empty x ((rep_iff _ _).mp h)),rfl⟩
  | succ n ih =>
    obtain ⟨s,e,h⟩ := ih
    have ne : (num M n).v ∉ s := fun ha => ir (num M n)
      (show M.mem (num M n).v (num M n).v from by
        have hb := (rep_iff s _).mpr ha
        rwa [← e] at hb)
    refine ⟨insert (num M n).v s,M.ext _ _ fun x => ?_,by rw [Finset.card_insert_of_notMem ne,h]⟩
    rw [num,IU311Internal.mem_succ,rep_iff,Finset.mem_insert,← rep_iff,← e,or_comm]

theorem standard_pow (M : Model.{u}) (n : ℕ) : PowTwo M (num M n) (num M (2^n)) := by
  obtain ⟨s,e,h⟩ := rep_num M n
  let t := s.powerset.image (rep M)
  have eq : M.power (num M n).v = rep M t := by
    apply M.ext
    intro y
    rw [M.power_spec,e,rep_iff,Finset.mem_image]
    constructor
    · intro h'
      obtain ⟨u,su,rfl⟩ := represented_subset h'
      exact ⟨_,Finset.mem_powerset.mpr su,rfl⟩
    · rintro ⟨u,su,rfl⟩
      exact (rep_sub _ _).mpr (Finset.mem_powerset.mp su)
  have card : t.card = 2^n := by
    unfold t
    rw [Finset.card_image_of_injective _ (rep_inj M),Finset.card_powerset,h]
  unfold PowTwo
  rw [eq,← card]
  exact rep_size _

theorem standard_minus (M : Model.{u}) (n j : ℕ) :
    Minus M (num M n) (num M j) (num M (n-j)) := by
  obtain ⟨s,e,h⟩ := rep_num M n
  obtain ⟨t,g,k⟩ := rep_num M j
  have eq : diff M (num M n).v (num M j).v = rep M (s \ t) := by
    apply M.ext
    intro x
    rw [diff_iff,e,g,rep_iff,rep_iff,rep_iff,Finset.mem_sdiff]
  have card : (s \ t).card = n-j := by
    rcases Nat.le_total j n with l|l
    · have sub := num_sub (num_le M l)
      rw [e,g,rep_sub] at sub
      rw [Finset.card_sdiff_of_subset sub,h,k]
    · have sub := num_sub (num_le M l)
      rw [e,g,rep_sub] at sub
      rw [Finset.sdiff_eq_empty_iff_subset.mpr sub,Finset.card_empty,Nat.sub_eq_zero_of_le l]
  unfold Minus
  rw [eq,← card]
  exact rep_size _

theorem standard_choose (M : Model.{u}) (n j : ℕ) :
    Choose M (num M n) (num M j) (num M (Nat.choose n j)) := by
  obtain ⟨s,e,h⟩ := rep_num M n
  let t := (s.powersetCard j).image (rep M)
  have eq : chooseSet M (num M n).v (num M j).v = rep M t := by
    apply M.ext
    intro y
    rw [choose_iff,e,rep_iff,Finset.mem_image]
    constructor
    · rintro ⟨h',sz⟩
      obtain ⟨u,su,rfl⟩ := represented_subset h'
      exact ⟨_,Finset.mem_powersetCard.mpr ⟨su,num_inj M ((rep_size _).unique sz)⟩,rfl⟩
    · rintro ⟨u,su,rfl⟩
      obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp su
      exact ⟨(rep_sub _ _).mpr sub,by rw [← card]; exact rep_size _⟩
  have card : t.card = Nat.choose n j := by
    unfold t
    rw [Finset.card_image_of_injective _ (rep_inj M),Finset.card_powersetCard,h]
  unfold Choose
  rw [eq,← card]
  exact rep_size _

theorem standard_coeff (M : Model.{u}) (n j : ℕ) :
    Coefficient M (num M n) (num M j) (num M (Nat.choose (2^j-1-j) (n-j))) :=
  ⟨_,_,_,_,standard_pow M j,standard_minus M (2^j) 1,
    standard_minus M (2^j-1) j,standard_minus M n j,standard_choose _ _ _⟩

theorem sample (M : Model.{u}) (n b : ℕ)
    (h : (∀ i : Fin n, Nat.choose (2^(i.val+1)-1-(i.val+1)) (n-(i.val+1)) ≤ b) ∧
      ∃ i : Fin n, Nat.choose (2^(i.val+1)-1-(i.val+1)) (n-(i.val+1)) = b) :
    Maximum M (num M n) (num M b) := by
  obtain ⟨u,i,eq⟩ := h
  constructor
  · intro j pj lj
    obtain ⟨k,hk,rfl⟩ := small_num lj
    cases k with
    | zero => exact (ir (0 : N M) pj).elim
    | succ k => exact ⟨_,standard_coeff _ _ _,num_le M (u ⟨k,hk⟩)⟩
  · refine ⟨num M (i.val+1),llt (zle _) (next _),num_le M i.isLt,?_⟩
    rw [← eq]
    exact standard_coeff _ _ _

theorem initial (M : Model.{u}) :
    Maximum M (num M 1) (num M 1) ∧ Maximum M (num M 2) (num M 1) ∧
    Maximum M (num M 3) (num M 1) ∧ Maximum M (num M 4) (num M 4) ∧
    Maximum M (num M 5) (num M 11) ∧ Maximum M (num M 6) (num M 55) :=
  ⟨sample M 1 1 (by decide),sample M 2 1 (by decide),sample M 3 1 (by decide),
   sample M 4 4 (by decide),sample M 5 11 (by decide),sample M 6 55 (by decide)⟩

end IU324AD
