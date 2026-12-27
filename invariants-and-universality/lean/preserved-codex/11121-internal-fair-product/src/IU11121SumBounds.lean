import IU11121GridOrder
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}
variable {D E F K M L : N V} {l h o z : V.obj}

def PlusWitness (V : ZFCModel.{0}) (x y r : V.obj) :=
  ∃ p q t, (V.mem p x ∨ p = V.ordered V.empty V.one) ∧
    (V.mem q y ∨ q = V.ordered V.empty V.one) ∧ RatSum V.toSets p q t ∧ RatLT V.toSets r t

theorem operand (cx : Cut V.toSets x) (p' : V.mem p x ∨ p = V.ordered V.empty V.one) :
    ∃ a b : N V, 0 < b ∧ p = frac a b ∧
      ∀ m, 0 < m → a*m ≤ (idx V x m+1)*b := by
  rcases p' with h|e
  · obtain ⟨a,b,_,bp,rfl⟩ := read_pos (cx.2.1 _ h).1
    exact ⟨a,b,bp,rfl,fun _ hm => fraction_bound cx bp hm h⟩
  · exact ⟨0,1,N.one_pos,e,fun _ _ => by rw [zero_mul]; exact N.nonneg _⟩

theorem witness_bound (cx : Cut V.toSets x) (cy : Cut V.toSets y) (hm : 0 < M)
    (hb : 0 < B) (h : PlusWitness V x y (frac A B)) :
    A*M < (idx V x M+idx V y M+2)*B := by
  obtain ⟨p,q,t,u,v,s,l⟩ := h
  obtain ⟨i,j,jp,rfl,il⟩ := operand cx u
  obtain ⟨k,d,dp,rfl,kl⟩ := operand cy v
  obtain rfl := (frac_sum jp dp).mp s
  have lt := (frac_lt hb (times_pos jp dp)).mp l
  have le : (i*d+k*j)*M ≤ (idx V x M+idx V y M+2)*(j*d) := by
    calc
      _ = i*M*d+k*M*j := by ring
      _ ≤ (idx V x M+1)*j*d + (idx V y M+1)*d*j :=
        add_le_add (mul_le_mul_of_nonneg_right (il M hm) dp.le)
          (mul_le_mul_of_nonneg_right (kl M hm) jp.le)
      _ = _ := by ring
  apply (times_iff (times_pos jp dp)).mp
  calc
    _ = A*(j*d)*M := by ring
    _ < (i*d+k*j)*B*M := times_lt lt hm
    _ = (i*d+k*j)*M*B := by ring
    _ ≤ _ := by rw [mul_right_comm _ B (j*d)]; exact mul_le_mul_of_nonneg_right le hb.le

theorem grid_element (cx : Cut V.toSets x) (hm : 0 < M) :
    ∃ a b : N V, 0 < b ∧ (V.mem (frac a b) x ∨ frac a b = V.ordered V.empty V.one) ∧
      a*M = idx V x M*b := by
  rcases below_grid cx hm with e|h
  · exact ⟨0,1,N.one_pos,.inr rfl,by rw [e,mul_one,zero_mul]⟩
  · exact ⟨_,_,hm,.inl h,rfl⟩

theorem grid_witness (cx : Cut V.toSets x) (cy : Cut V.toSets y) (hm : 0 < M)
    (hb : 0 < B) (h : A*M < (idx V x M+idx V y M)*B) : PlusWitness V x y (frac A B) := by
  obtain ⟨i,j,jp,z,e⟩ := grid_element cx hm
  obtain ⟨k,d,dp,w,f⟩ := grid_element cy hm
  refine ⟨_,_,_,z,w,(frac_sum jp dp).mpr rfl,(frac_lt hb (times_pos jp dp)).mpr ?_⟩
  apply (times_iff hm).mp
  calc
    _ = A*M*(j*d) := by ring
    _ < (idx V x M+idx V y M)*B*(j*d) := times_lt h (times_pos jp dp)
    _ = (idx V x M*j*d+idx V y M*d*j)*B := by ring
    _ = _ := by rw [← e,← f]; ring

theorem sum_grid (cx : Cut V.toSets x) (cy : Cut V.toSets y) (cz : Cut V.toSets z)
    (ad : Add V.toSets x y z) (hm : 0 < M) :
    idx V x M + idx V y M ≤ idx V z M + 1 ∧
    idx V z M ≤ idx V x M + idx V y M + 2 := by
  rcases ad with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,_,_,eq⟩
  · rw [idx_zero V hm cx,zero_add]; exact ⟨le_add_of_nonneg_right (N.nonneg _),le_add_of_nonneg_right (N.nonneg _)⟩
  · rw [idx_zero V hm cy,add_zero]; exact ⟨le_add_of_nonneg_right (N.nonneg _),le_add_of_nonneg_right (N.nonneg _)⟩
  constructor
  · apply le_of_not_gt
    intro h
    exact over_grid cz hm ((eq _).mpr ⟨positive (next_pos _) hm,
      grid_witness cx cy hm hm (times_lt h hm)⟩)
  · rcases below_grid cz hm with e|h
    · rw [e]; exact N.nonneg _
    · exact ((times_iff hm).mp (witness_bound cx cy hm hm ((eq _).mp h).2)).le

end
end IU11121.ProductSpace

