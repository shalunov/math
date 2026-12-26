import IU844Numeral
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
set_option maxHeartbeats 20000000
set_option maxRecDepth 6500

namespace Num
variable {A : Arithmetic M} {x y z : Num A}

theorem distrib (x y z : Num A) : x*(y+z) = x*y+x*z := by
  let R := fun i => ∃ j k v, NAdd y.val i j ∧ NMul x.val i k ∧ NAdd (x*y).val k v ∧
    NMul x.val j v ∧ j ∈ᵐ A.w ∧ k ∈ᵐ A.w ∧ v ∈ᵐ A.w
  refine induction (fun i => x*(y+i) = x*y+x*i) R ?_ ?_ ?_ ?_ z
  · unfold R
    repeat' first | apply FO.add | apply FO.mul | in_step
  · intro i
    constructor
    · intro h
      exact ⟨_,_,_,add y i,mul x i,add (x*y) (x*i),h ▸ mul x (y+i),
        (y+i).mem,(x*i).mem,(x*y+x*i).mem⟩
    · rintro ⟨j,k,v,h,p,q,r,jw,kw,vw⟩
      rw [add_eq y i ⟨j,jw⟩ h,mul_eq x i ⟨k,kw⟩ p]
      exact (mul_eq _ _ ⟨v,vw⟩ r).trans (add_eq _ _ ⟨v,vw⟩ q).symm
  · rw [add_z,mul_z,add_z]
  · intro i ih
    rw [add_s,mul_s,mul_s,ih,assoc_add]

theorem assoc_mul (x y z : Num A) : x*y*z = x*(y*z) := by
  let R := fun i => ∃ j k, NMul y.val i j ∧ NMul x.val j k ∧ NMul (x*y).val i k ∧
    j ∈ᵐ A.w ∧ k ∈ᵐ A.w
  refine induction (fun i => x*y*i = x*(y*i)) R ?_ ?_ ?_ ?_ z
  · unfold R
    repeat' first | apply FO.mul | in_step
  · intro i
    constructor
    · intro h
      exact ⟨_,_,mul y i,mul x (y*i),h ▸ mul (x*y) i,(y*i).mem,(x*(y*i)).mem⟩
    · rintro ⟨j,k,h,p,q,jw,kw⟩
      rw [mul_eq y i ⟨j,jw⟩ h]
      exact (mul_eq _ _ ⟨k,kw⟩ q).trans (mul_eq _ _ ⟨k,kw⟩ p).symm
  · rw [mul_z,mul_z,mul_z]
  · intro i ih
    rw [mul_s,mul_s,ih,distrib]

theorem mul_o (x : Num A) : x*1 = x := by
  have h := mul_s x 0
  rw [comm_add 0,add_z,mul_z,comm_add,add_z] at h
  exact h

noncomputable instance rig : CommSemiring (Num A) where
  add_comm := comm_add
  add_assoc := assoc_add
  zero_add v := (comm_add _ _).trans (add_z v)
  add_zero := add_z
  mul_comm := comm_mul
  mul_assoc := assoc_mul
  mul_zero := mul_z
  zero_mul v := (comm_mul _ _).trans (mul_z v)
  mul_one := mul_o
  one_mul v := (comm_mul _ _).trans (mul_o v)
  left_distrib := distrib
  right_distrib x y z := by rw [comm_mul,distrib,comm_mul z x,comm_mul z y]
  nsmul := nsmulRec

theorem nonneg (x : Num A) : 0 ≤ x := fun i h => absurd h (A.ez i)
theorem succ_lt (x : Num A) : x < x + 1 := (succ x).mem
theorem succ_le : x + 1 ≤ y ↔ x < y :=
  ⟨fun h => h _ (succ x).mem,fun h => A.zf.succSub A.hw y.mem (succ x) h⟩
theorem lt_succ : x < y+1 ↔ x ≤ y :=
  ((succ y) x.val).trans (A.zf.natLE A.hw x.mem y.mem).symm

theorem exists_plus (le : x ≤ y) : ∃ z, y = x+z := by
  obtain ⟨B,d⟩ := A.zf.diff y.val x.val
  have by' : Sub B y.val := fun v h => ((d v).1 h).1
  obtain ⟨i,iw,e⟩ := finiteBelow A.zf A.hw ⟨_,y.mem,A.zf.equipSelf _⟩ (by'.embeds A.zf)
  refine ⟨⟨i,iw⟩,(add_eq _ _ _ ⟨x.val,B,fun v vx vb => ((d v).1 vb).2 vx,?_,
    A.zf.equipSelf _,e⟩).symm⟩
  intro v
  exact ⟨fun h => (Classical.em (v ∈ᵐ x.val)).imp_right (fun t => (d v).2 ⟨h,t⟩),
    fun h => h.elim (le v) (by' v)⟩

theorem self_le (x y : Num A) : x ≤ x + y := by
  obtain ⟨U,V,_,h,ex,_⟩ := add x y
  have sub : Sub U (x+y).val := fun i hi => (h i).2 (.inl hi)
  exact A.zf.byInjection A.hw x.mem (x+y).mem (ex.embeds.trans (sub.embeds A.zf) A.zf)

theorem mono (h : x ≤ y) (z : Num A) : z+x ≤ z+y := by
  obtain ⟨v,rfl⟩ := exists_plus h
  rw [← add_assoc]
  exact self_le _ _

theorem strict (h : x < y) (z : Num A) : z+x < z+y := by
  apply succ_le.mp
  rw [add_assoc]
  exact mono (succ_le.mpr h) _

theorem strict_mul (hz : 0 < z) (h : x < y) : z*x < z*y := by
  obtain ⟨v,hv⟩ := exists_plus (succ_le.mpr h)
  rw [hv,mul_add,mul_add,mul_one]
  have oz : 1 ≤ z := by simpa using (succ_le.mpr hz)
  exact lt_of_lt_of_le (succ_lt _) ((mono oz _).trans (self_le _ _))

instance order : IsStrictOrderedRing (Num A) where
  add_le_add_left x y h z := by rw [add_comm x,add_comm y]; exact mono h z
  le_of_add_le_add_left z x y h := le_of_not_gt (fun p => not_lt_of_ge h (strict p z))
  zero_le_one := nonneg _
  exists_pair_ne := ⟨0,1,ne_of_lt (show (0 : Num A) < 1 from A.so.mem)⟩
  mul_lt_mul_of_pos_left _ c _ _ h := strict_mul c h
  mul_lt_mul_of_pos_right z c x y h := by rw [mul_comm x,mul_comm y]; exact strict_mul c h

instance canon : CanonicallyOrderedAdd (Num A) where
  exists_add_of_le := exists_plus
  le_add_self a b := by rw [add_comm]; exact self_le _ _
  le_self_add := self_le

end Num
end IU844
