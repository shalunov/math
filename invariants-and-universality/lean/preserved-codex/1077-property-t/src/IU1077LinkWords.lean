import IU1077LinkCounts
set_option autoImplicit false
open scoped Classical commutatorElement
namespace IU1077.Cap
noncomputable section
open Function

def b (a : Coord) : E := z^a.1*y^a.2.1*x^a.2.2
def a (i : ℕ) : E := t*r^i

theorem z7 : z^7 = 1 := by
  have h := xy 7
  rw [local_rels.2.1,mul_one,mul_one] at h
  exact mul_right_cancel (h.symm.trans (one_mul x).symm)
theorem t2 : t^2 = 1 := local_rels.2.2.2.2.2.1
theorem r73 : r^73 = 1 := local_rels.2.2.2.2.2.2.1

theorem xy_pow (m n : ℕ) : x^m*y^n = z^(m*n)*y^n*x^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',mul_assoc,ih,← mul_assoc,← mul_assoc,(xz.pow_right _).eq,
      mul_assoc _ x,xy,Nat.succ_mul,pow_add]
    simp only [mul_assoc]

theorem b_mul (i j : Coord) : b i * b j = b (normMul i j) := by
  unfold b normMul
  dsimp
  rw [← pow_eq_pow_mod _ z7,← pow_eq_pow_mod _ local_rels.2.1,← pow_eq_pow_mod _ local_rels.1]
  have he (q : ℕ) : Commute (y^i.2.1) (z^q) := (yz.pow_left _).pow_right _
  rw [mul_assoc _ (y^j.2.1),← mul_assoc _ (z^j.1),mul_assoc (z^i.1),mul_assoc (z^i.1),
    (((he j.1).mul_left ((xz.pow_left i.2.2).pow_right j.1)) : Commute _ _).eq]
  simp only [pow_add,mul_assoc]
  rw [← mul_assoc (x^i.2.2),xy_pow]
  simp only [mul_assoc]
  rw [← mul_assoc (y^i.2.1),(he _).eq]
  simp only [mul_assoc]

theorem b_pow (g : Coord) (i : ℕ) : b (powCoord g i) = b g ^ i := by
  induction i with
  | zero => simp [powCoord,b]
  | succ i ih => rw [powCoord,← b_mul,ih,pow_succ']

theorem a_mul (i j : ℕ) : a i * a j = r ^ ((72*i+j)%73) := by
  rw [a,a,tr i,← mul_assoc, mul_assoc (r^_),← pow_two,t2,mul_one,← pow_add]
  exact pow_eq_pow_mod _ r73

theorem a_sq (i : ℕ) : a i ^ 2 = 1 := by
  rw [pow_two,a_mul,show (72*i+i)%73 = 0 by omega,pow_zero]

abbrev Xc : Coord := (0,0,1)
abbrev Yc : Coord := (0,1,0)
abbrev Zc : Coord := (1,0,0)
theorem bx : b Xc = x := by simp [b]
theorem byc : b Yc = y := by simp [b]
theorem bz : b Zc = z := by simp [b]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 1500000 in
theorem left_coord (g : Coord) (h : g = Xc ∨ g = Yc ∨ g = Zc) :
    List.Perm (vertices.map (normMul g)) vertices := by
  rcases h with rfl|rfl|rfl <;> apply by_sort key 9 <;> decide +kernel

theorem line7 (g : Coord) (h : g ∈ lines) : b g ^ 7 = 1 := by
  rw [← b_pow]
  have hp : powCoord g 7 = (0,0,0) := by
    simp only [lines,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  rw [hp]
  simp [b]

theorem negative {g : E} {m : ℕ} (h : g^m = 1) (i j : ℕ) (e : j+i = m) :
    g ^ (-(i : ℤ)) = g^j := by
  rw [zpow_neg,zpow_natCast]
  exact inv_eq_of_mul_eq_one_left (by rw [← pow_add,e,h])

set_option maxHeartbeats 1000000 in
theorem mixed : ∀ p ∈ lines.zip refls, Commute (b p.1) (a p.2) := by
  have h : ∀ w ∈ words x y z t r, w = 1 :=
    (eval_words (PresentedGroup.mk rels)).mp fun _ hw => PresentedGroup.one_of_mem hw
  simp only [words,List.forall_mem_cons] at h
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := h
  have ix : x⁻¹ = x^6 := inv_eq_of_mul_eq_one_left (by rw [← pow_succ]; exact local_rels.1)
  have iz : z⁻¹ = z^6 := inv_eq_of_mul_eq_one_left (by rw [← pow_succ]; exact z7)
  have nx2 : x^(-2:ℤ) = x^5 := negative local_rels.1 2 5 rfl
  have nx3 : x^(-3:ℤ) = x^4 := negative local_rels.1 3 4 rfl
  have nz2 : z^(-2:ℤ) = z^5 := negative z7 2 5 rfl
  have nz3 : z^(-3:ℤ) = z^4 := negative z7 3 4 rfl
  have nr34 : r^(-34:ℤ) = r^39 := negative r73 34 39 rfl
  have nr32 : r^(-32:ℤ) = r^41 := negative r73 32 41 rfl
  have nr29 : r^(-29:ℤ) = r^44 := negative r73 29 44 rfl
  have nr25 : r^(-25:ℤ) = r^48 := negative r73 25 48 rfl
  have nr19 : r^(-19:ℤ) = r^54 := negative r73 19 54 rfl
  have nr11 : r^(-11:ℤ) = r^62 := negative r73 11 62 rfl
  rw [ix,iz,nx2,nx3,nz3,nz2,nr34,nr32,nr29,nr25,nr19,nr11] at h
  simp only [← bx,← byc,← bz,← b_pow,commutatorElement_eq_one_iff_mul_comm] at h
  simp only [b_mul] at h
  simp only [lines,refls,List.zip_cons_cons,List.zip_nil_left,List.forall_mem_cons,
    a,pow_zero,mul_one,pow_one]
  simp only [powCoord,normMul,Xc,Yc,Zc,Nat.reduceAdd,Nat.reduceMul,Nat.reduceMod] at h
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,_⟩ := h
  exact ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,by simp⟩

end
end IU1077.Cap
