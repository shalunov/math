import StakeNat

/-! Four slots per parent slot. A missing response is assigned one
more than the largest legal offer. Capacities are truncated at zero. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section
local infixl:65 " ⊞ " => h.stakeAdd
local infix:50 " ≼ " => stakeLe
local infix:50 " ≺ " => stakeLt
local notation "Z" => h.bz
local notation "S" => h.bs
variable {a b c d i j k : BN M}

def stDouble (a : BN M) := a ⊞ a
def stFour (a : BN M) := h.stDouble (h.stDouble a)

local notation "D₂" => h.stDouble
local notation "D₄" => h.stFour

theorem st_four_add (a b : BN M) : D₄ (a ⊞ b) = D₄ a ⊞ D₄ b := by
  unfold stFour stDouble
  rw [h.st_swap a b a b,h.st_swap (a ⊞ a) (b ⊞ b) (a ⊞ a) (b ⊞ b)]

theorem st_four_s (a : BN M) : D₄ (S a) = S (S (S (S (D₄ a)))) := by
  simp only [stFour, stDouble,h.st_sadd,h.st_succ]

theorem st_four_le (le : a ≼ b) : D₄ a ≼ D₄ b :=
  h.st_add_le (h.st_add_le le le) (h.st_add_le le le)

theorem st_split (lim : a ≼ i ⊞ j) : ∃ x y, x ≼ i ∧ y ≼ j ∧ x ⊞ y = a := by
  rcases h.st_lt_or i a with lt|le
  · obtain ⟨r,rfl⟩ := h.st_diff (h.st_le lt)
    exact ⟨i,r,fun _ e => e,(h.st_left i).mp lim,rfl⟩
  · exact ⟨a,Z,le,h.st_zle _,h.st_zero _⟩

/-- Remainder of the child's denominator after reserving the selected
stake and one slack unit. Even the sentinel case satisfies the upper bound. -/
theorem st_rest (d p : BN M) :
    ∃ r, d ≼ S (S p) ⊞ r ∧ (Z ≺ r → S (S p) ⊞ r ≼ d) := by
  rcases h.st_lt_or d (S (S p)) with lt|le
  · exact ⟨Z,by rw [h.st_zero]; exact h.st_le lt,fun z => (h.empty z).elim⟩
  obtain ⟨r,e⟩ := h.st_diff le
  exact ⟨r,by rw [e]; exact fun _ u => u, fun _ => by rw [e]; exact fun _ u => u⟩

/-- The two predecessor cuts leave enough room to route four copies of b.
Using the weak bound on the cuts wastes at most one spare slot. -/
theorem st_capacity {p q l r : BN M} (parent : S (a ⊞ b) ≼ d)
    (cuts : p ⊞ q ≺ D₄ a)
    (left : D₂ d ≼ S (S p) ⊞ l) (right : D₂ d ≼ S (S q) ⊞ r) :
    D₄ b ≼ l ⊞ r := by
  have low := h.st_four_le parent
  rw [h.st_four_s,h.st_four_add] at low
  have high := h.st_add_le left right
  rw [h.st_swap] at high
  simp only [h.st_sadd,h.st_succ] at high
  have z := st_trans low high
  rw [h.st_ss,h.st_ss,h.st_ss,h.st_ss] at z
  apply (h.st_left (D₄ a)).mp
  exact st_trans z ((h.st_mono _).mpr (h.st_le cuts))

theorem st_offer {p q : BN M} (hp : p ≼ D₂ d) (hq : q ≼ D₂ d)
    (no : ∀ x y, x ≼ D₂ d → y ≼ D₂ d → x ⊞ y = D₄ a → p ≺ x ∨ q ≺ y) :
    p ⊞ q ≺ D₄ a := by
  apply (h.st_lt_or _ _).resolve_right
  intro e
  obtain ⟨x,y,xp,yq,ex⟩ := h.st_split e
  exact (no x y (st_trans xp hp) (st_trans yq hq) ex).elim
    (fun v => h.st_not v xp) (fun v => h.st_not v yq)

theorem st_first {p q : BN M}
    (e : p ⊞ q = D₄ a) (ha : Z ≺ a) : Z ≺ p ∨ Z ≺ q := by
  by_cases x : Z ≺ p
  · exact .inl x
  by_cases y : Z ≺ q
  · exact .inr y
  have z := h.st_antisymm ((h.st_lt_or Z p).resolve_left x) (h.st_zle _)
  have w := h.st_antisymm ((h.st_lt_or Z q).resolve_left y) (h.st_zle _)
  rw [z,w,h.st_zero] at e
  have le : a ≼ D₄ a := st_trans (h.st_grow a a) (h.st_grow (D₂ a) (D₂ a))
  exact (h.st_not ha (by rw [e]; exact le)).elim

/-- Least positive stake admitted by an internal bank of responses.
If the bank is empty the reported predecessor is d itself. -/
theorem st_min {B : V} (d : BN M)
    (typed : ∀ x, M.E x B → M.E x M.N ∧ M.E M.zero x ∧ M.Sub x d.val) :
    ∃ p, p ≼ d ∧ (∀ x : BN M, M.E x.val B → p ≺ x) ∧
      (p ≺ d → M.E (S p).val B) := by
  by_cases ex : ∃ x, M.E x B
  case neg =>
    exact ⟨d,fun _ e => e,fun _ x => (ex ⟨_,x⟩).elim,fun e => (h.nonmem_self e).elim⟩
  let Q := fun k => (∃ x, M.E x k ∧ M.E x B) →
    ∃ m, M.E m B ∧ ∀ j, M.E j m → ¬ M.E j B
  have finite : Q (M.succ d.val) := by
    refine h.nat_ind Q (by unfold Q; zf_form)
      (fun ⟨_,e,_⟩ => (h.empty e).elim) ?_ (h.ind.2 _ d.property)
    intro n _ ih w
    by_cases l : ∃ x, M.E x n ∧ M.E x B
    · exact ih l
    obtain ⟨x,hx,xb⟩ := w
    obtain rfl := (h.succ.mp hx).resolve_left (fun e => l ⟨_,e,xb⟩)
    exact ⟨_,xb,fun j e b => l ⟨j,e,b⟩⟩
  obtain ⟨x,hx⟩ := ex
  obtain ⟨nx,_,sx⟩ := typed x hx
  obtain ⟨m,bm,min⟩ := finite ⟨x,(h.st_lts (a:=⟨x,nx⟩) (b:=d)).mpr sx,hx⟩
  obtain ⟨nm,pm,sm⟩ := typed m bm
  rcases h.predecessor nm with rfl|⟨p,np,rfl⟩
  · exact (h.empty pm).elim
  let t : BN M := ⟨p,np⟩
  refine ⟨t,h.st_le ((h.st_sle (a:=t) (b:=d)).mp sm),?_,fun _ => bm⟩
  intro y yb
  exact h.st_sle.mp ((h.st_lt_or y (S t)).resolve_left (fun e => min _ e yb))

end
end IU872.ZF.Ops.Model

