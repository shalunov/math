import IUOrbit

/-! Half-readability independent of alphabet permutations, including a
different injective renaming inside every fine pattern and reversed order. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Symbolic.Feldman
variable {s T K D : ℕ}

theorem next_letter (hs : 2 ≤ s) {r : ℕ} (hr : 0 < r) (x : ℕ) :
    letter s r x ≠ letter s r (x+r) := by
  unfold letter
  rw [Nat.add_div_right _ hr,← Nat.mod_add_mod (x/r) s 1]
  have hh := Nat.mod_lt (x/r) (by omega : 0 < s)
  by_cases ht : (x/r)%s + 1 = s
  · rw [ht,Nat.mod_self];omega
  · rw [Nat.mod_eq_of_lt (by omega : (x/r)%s + 1 < s)];omega

theorem increments (hs : 8 ≤ s) (ht : 0 < T) {r t : ℕ}
    (h : r < t) {x y m : ℕ} (hm : 2*run s T r < m)
    (he : ∀ i < m, ∀ j < m, letter s (run s T t) (y+i) = letter s (run s T t) (y+j) →
      letter s (run s T r) (x+i) = letter s (run s T r) (x+j)) : False := by
  let u := run s T r
  let v := run s T t
  have hu : 0 < u := runs_pos (by omega) ht r
  have hv : 0 < v := runs_pos (by omega) ht t
  have hg : 2*u ≤ v := le_trans (Nat.mul_le_mul_right _ (by nlinarith : 2 ≤ s*s))
    (runs_grow (by omega) h)
  have hq : (y+u+u)/v ≤ y/v + 1 := by
    rw [← Nat.add_div_right y hv]
    exact Nat.div_le_div_right (by omega)
  by_cases h₀ : y/v = (y+u)/v
  · apply next_letter (by omega : 2 ≤ s) hu x
    simpa only [add_zero] using he 0 (by omega) u (by omega)
      (by rw [add_zero,letter,letter]; exact congrArg (· % s) h₀)
  · have h₁ : (y+u)/v = (y+u+u)/v := by
      have := Nat.div_le_div_right (c := v) (show y ≤ y+u by omega)
      have := Nat.div_le_div_right (c := v) (show y+u ≤ y+u+u by omega)
      omega
    apply next_letter (by omega : 2 ≤ s) hu (x+u)
    rw [add_assoc]
    exact he u (by omega) (u+u) (by omega)
      (by rw [← add_assoc,letter,letter];exact congrArg (· % s) h₁)

def Cells {X : Type} (s T : ℕ) (a : Fin K) (b : Bool) (f : ℕ → X) (D : ℕ) :=
  let C := span s (K*D) T
  ∀ d : Fin D, ∀ i < C, ∀ j < C,
    f (C*d.val+i) = f (C*d.val+j) ↔
    letter s (run s T (rank a (order b d)).val) i =
    letter s (run s T (rank a (order b d)).val) j

variable {X : Type} {a t : Fin K} {b c : Bool} {f g : ℕ → X}

theorem compare_cells (hs : 8 ≤ s) (ht : 0 < T)
    (hf : Cells s T a b f D) (hg : Cells s T t c g D) (d e : Fin D)
    {x y m : ℕ} (hx : x+m ≤ span s (K*D) T) (hy : y+m ≤ span s (K*D) T)
    (he : ∀ l < m, f (span s (K*D) T*d.val+(x+l)) =
        g (span s (K*D) T*e.val+(y+l))) :
    let r := (rank a (order b d)).val
    let u := (rank t (order c e)).val
    (r < u → m ≤ 2*run s T r) ∧ (u < r → m ≤ 2*run s T u) := by
  have hh (i : ℕ) (hi : i < m) (j : ℕ) (hj : j < m) :=
    (hf d (x+i) (by omega) (x+j) (by omega)).symm.trans
      ((by rw [he i hi, he j hj] : _ ↔ g (span s (K*D) T*e.val+(y+i)) =
        g (span s (K*D) T*e.val+(y+j))).trans (hg e (y+i) (by omega) (y+j) (by omega)))
  exact ⟨fun h => le_of_not_gt fun hm => increments hs ht h hm
      (x := x) (y := y) (fun i hi j hj => (hh i hi j hj).mpr),
    fun h => le_of_not_gt fun hm => increments hs ht h hm
      (x := y) (y := x) (fun i hi j hj => (hh i hi j hj).mp)⟩

theorem identify (hs : 8 ≤ s) (ht : 0 < T)
    (hf : Cells s T a b f D) (hg : Cells s T t c g D) (d e : Fin D)
    {x y m : ℕ} (hx : x+m ≤ span s (K*D) T) (hy : y+m ≤ span s (K*D) T)
    (hm : span s (K*D) T ≤ 2*m)
    (he : ∀ l < m, f (span s (K*D) T*d.val+(x+l)) =
        g (span s (K*D) T*e.val+(y+l))) :
    a = t ∧ order b d = order c e := by
  have h := compare_cells hs ht hf hg d e hx hy he
  have low (r : Fin (K*D)) : 2*run s T r.val < m := by
    have h' := many_runs (T := T) (by omega : 0 < s) r
    have hu := runs_pos (by omega : 0 < s) ht r.val
    have hb : 5 ≤ s^3 := le_trans (by decide : 5 ≤ (8:ℕ)^3) (Nat.pow_le_pow_left hs _)
    linarith [Nat.mul_le_mul_right (run s T r.val) hb]
  apply rank_inj
  apply Fin.ext
  rcases lt_trichotomy (rank a (order b d)).val (rank t (order c e)).val with hl|hl|hl
  · exact False.elim ((low _).not_ge (h.1 hl))
  · exact hl
  · exact False.elim ((low _).not_ge (h.2 hl))

theorem first_cells (hs : 8 ≤ s) (ht : 0 < T) (hD : 4 ≤ D)
    (hf : Cells s T a b f D) (hg : Cells s T t c g D) (u : ℕ)
    (hu : u + 2*span s (K*D) T ≤ D * span s (K*D) T)
    (he : ∀ l < 2*span s (K*D) T, f (u+l) = g l) :
    a = t ∧ b = c ∧ 2*u ≤ span s (K*D) T := by
  let C := span s (K*D) T
  have hc : 0 < C := Nat.mul_pos (pow_pos (by omega) _) ht
  change u+2*C ≤ D*C at hu
  have hq : ∃ q x y m : ℕ, x+m ≤ C ∧ y+m ≤ C ∧ C ≤ 2*m ∧
      u + y = C*q+x := by
    have hd := Nat.div_add_mod u C
    have hm := Nat.mod_lt u hc
    by_cases h : 2*(u%C) ≤ C
    · exact ⟨u/C,u%C,0,C-u%C,by omega,by omega,by omega,by omega⟩
    · exact ⟨u/C+1,0,C-u%C,u%C,by omega,by omega,by omega,by rw [mul_add,mul_one];omega⟩
  obtain ⟨q,x,y,m,hx,hy,hm,heq⟩ := hq
  have hq' : q+1 < D := by
    by_contra! hn
    have h := Nat.mul_le_mul_left C hn
    rw [mul_add,mul_one,mul_comm C D] at h;omega
  have hi (j : ℕ) (hj : j ≤ 1) : a = t ∧
      order b (⟨q+j,by omega⟩ : Fin D) = order c (⟨j,by omega⟩ : Fin D) := by
    apply identify hs ht hf hg _ _ hx hy hm
    intro l hl
    have hj' := Nat.mul_le_mul_left C hj
    rw [mul_one] at hj'
    change f (C*(q+j)+(x+l)) = g (C*j+(y+l))
    rw [mul_add,show C*q+C*j+(x+l) = u+(C*j+(y+l)) by omega]
    exact he _ (by change _ < 2*C;omega)
  obtain ⟨ha,h₀⟩ := hi 0 (by decide)
  have h₁ := (hi 1 le_rfl).2
  have ho : b = c ∧ q = 0 := by
    have hh := congrArg Fin.val h₀
    have hj := congrArg Fin.val h₁
    cases b <;> cases c <;>
      simp only [order,ite_eq_left,ite_eq_right,Bool.false_eq_true,not_false_eq_true,
        Equiv.refl_apply,Fin.revPerm_apply,Fin.val_rev] at hh hj <;> constructor <;> first | rfl | omega
  rw [ho.2,mul_zero] at heq
  exact ⟨ha,ho.1,by omega⟩

theorem no_short_slide (hs : 8 ≤ s) (_ht : 0 < T)
    (hf : Cells s T a b f D) (hg : Cells s T a b g D) (d : Fin D) (hd : d.val ≤ 1)
    {u : ℕ} (hu : 0 < u) (he : ∀ l < 2*span s (K*D) T, f (u+l) = g l) :
    run s T (rank a (order b d)).val ≤ u := by
  by_contra! hn
  let r := run s T (rank a (order b d)).val
  let C := span s (K*D) T
  have hr : r < C := by
    have h : s^3*r ≤ C := many_runs (by omega) _
    have hb : 2 ≤ s^3 := le_trans (by decide : 2 ≤ (8:ℕ)^3) (Nat.pow_le_pow_left hs _)
    linarith [Nat.mul_le_mul_right r hb,show u < r from hn]
  change u < r at hn
  have hdc : C*d.val ≤ C := by simpa using Nat.mul_le_mul_left C hd
  have hz := (hg d 0 (by omega) (r-u) (by omega)).mpr
    (by rw [letter,letter,Nat.div_eq_of_lt (by change 0 < r;omega),
      Nat.div_eq_of_lt (by change r-u < r;omega)])
  rw [← he _ (by change C*d.val+0 < 2*C;omega),← he _ (by change C*d.val+(r-u) < 2*C;omega),
    show u+(C*d.val+0) = C*d.val+u by omega,
    show u+(C*d.val+(r-u)) = C*d.val+r by omega] at hz
  have h0 := (hf d u (by omega) r hr).mp hz
  change letter s r u = letter s r r at h0
  rw [letter,letter,Nat.div_eq_of_lt hn,Nat.div_self (by omega),Nat.zero_mod,
    Nat.mod_eq_of_lt (by omega : 1 < s)] at h0
  contradiction

theorem skew_readable (hs : 8 ≤ s) (ht : 0 < T) (hD : 4 ≤ D)
    (hf : Cells s T a b f D) (hg : Cells s T t c g D) {u m : ℕ} (hu : 0 < u)
    (hend : u+m ≤ D*span s (K*D) T) (hm : D*span s (K*D) T/2 ≤ m)
    (he : ∀ l < m, f (u+l) = g l) : False := by
  let C := span s (K*D) T
  have hm' : 2*C ≤ m := by
    have := Nat.mul_le_mul_right C hD
    change D*C/2 ≤ m at hm;omega
  have hh (l : ℕ) (hl : l < 2*C) := he l (hl.trans_le hm')
  obtain ⟨rfl,rfl,hsu⟩ := first_cells hs ht hD hf hg u
    ((Nat.add_le_add_left hm' u).trans hend) hh
  let d : Fin D := ⟨0,by omega⟩
  let e : Fin D := ⟨1,by omega⟩
  have hg' := no_short_slide hs ht hf hg d (by exact Nat.zero_le _) hu hh
  have hf' := no_short_slide hs ht hf hg e (by exact le_rfl) hu hh
  have hc := compare_cells hs ht hf hg e d (x := 0) (y := C-u) (m := u)
    (by omega) (by omega) (fun l hl => by
      change f (C*1+(0+l)) = g (C*0+(C-u+l))
      rw [mul_one,mul_zero,zero_add,zero_add,show C+l = u+(C-u+l) by omega]
      exact hh _ (by omega))
  have hne : (rank a (order b e)).val ≠ (rank a (order b d)).val :=
    fun heq => (by decide : 1 ≠ (0:ℕ)) (congrArg Fin.val
      ((order b).injective (rank_inj (Fin.ext heq)).2))
  rcases lt_or_gt_of_ne hne with hl|hl
  · have h := hc.1 hl
    have hh' := (Nat.mul_le_mul_right (run s T (rank a (order b e)).val)
      (by nlinarith : 3 ≤ s*s)).trans (runs_grow (by omega) hl)
    omega
  · have h := hc.2 hl
    have hh' := (Nat.mul_le_mul_right (run s T (rank a (order b d)).val)
      (by nlinarith : 3 ≤ s*s)).trans (runs_grow (by omega) hl)
    omega

end ToralAbC.Symbolic.Feldman
