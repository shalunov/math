import IU1077Caprace
set_option autoImplicit false
open scoped Classical commutatorElement Pointwise
namespace IU1077.Cap
noncomputable section
open Subgroup Letter

theorem xz : Commute x z := commutatorElement_eq_one_iff_mul_comm.mp local_rels.2.2.2.1
theorem yz : Commute y z := commutatorElement_eq_one_iff_mul_comm.mp local_rels.2.2.2.2.1

theorem xy (n : ℕ) : x * y^n = z^n * y^n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x * y = z * y * x := by
      rw [← local_rels.2.2.1,commutatorElement_def]
      group
    rw [pow_succ' y,← mul_assoc,e,mul_assoc _ x,ih,pow_succ' z]
    simp only [mul_assoc]
    rw [← mul_assoc y,(yz.pow_right n).eq]
    simp only [mul_assoc]

theorem tr (n : ℕ) : t * r^n = r^(72*n) * t := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨_,_,_,_,_,a,b,c⟩ := local_rels
    have e : t * r = r^72 * t := by
      apply mul_right_cancel (b := t*r)
      rw [← mul_assoc,c]
      rw [← mul_assoc, mul_assoc (r^72), ← pow_two,a,mul_one,← pow_succ,b]
    rw [pow_succ r,← mul_assoc,ih,mul_assoc,e,← mul_assoc,← pow_add,Nat.mul_succ]

theorem torsion (i : Letter) : ∃ n : ℕ, gen i ^ (n+1) = 1 := by
  obtain ⟨a,b,_,_,_,c,d,_⟩ := local_rels
  cases i with
  | X => exact ⟨6,a⟩
  | Y => exact ⟨6,b⟩
  | Z =>
    have e := xy 7
    rw [b,mul_one,mul_one] at e
    exact ⟨6,mul_right_cancel (e.symm.trans (one_mul x).symm)⟩
  | T => exact ⟨1,c⟩
  | R => exact ⟨72,d⟩

theorem normal_form (φ : E →* E) (P : E → Prop) (hp : P 1)
    (hs : ∀ i w, P w → P (φ (gen i) * w)) (g : E) : P (φ g) := by
  obtain ⟨a,rfl⟩ := PresentedGroup.mk_surjective rels g
  have h (u : FreeGroup Letter) : ∀ w, P w → P (φ (PresentedGroup.mk rels u) * w) := by
    induction u with
    | one => simpa only [map_one,one_mul] using (fun (w : E) (hw : P w) => hw)
    | of i => exact hs i
    | inv_of i ih =>
      obtain ⟨n,hn⟩ := torsion i
      rw [pow_succ] at hn
      rw [map_inv]
      change ∀ w, P w → P (φ ((gen i)⁻¹) * w)
      rw [inv_eq_of_mul_eq_one_left hn,map_pow]
      clear hn
      induction n with
      | zero => simp
      | succ n step =>
        intro w hw
        rw [pow_succ',mul_assoc]
        exact hs i _ (step w hw)
    | mul u v hu hv =>
      intro w hw
      rw [map_mul,map_mul,mul_assoc]
      exact hu _ (hv w hw)
  simpa using h a 1 hp

theorem heisenberg_form (g : E) :
    ∃ i j k : ℕ, heisenberg g = z^i * y^j * x^k := by
  refine normal_form heisenberg (fun w => ∃ i j k : ℕ, w = z^i * y^j * x^k)
    ⟨0,0,0,by simp⟩ ?_ g
  rintro a _ ⟨i,j,k,rfl⟩
  rw [heisenberg_gen]
  cases a with
  | X =>
    refine ⟨i+j,j,k+1,?_⟩
    change x * _ = _
    rw [← mul_assoc,← mul_assoc,(xz.pow_right i).eq,mul_assoc _ x,xy,
      pow_add,pow_succ' x]
    simp only [mul_assoc]
  | Y =>
    refine ⟨i,j+1,k,?_⟩
    change y * _ = _
    rw [← mul_assoc,← mul_assoc,(yz.pow_right i).eq,pow_succ' y]
    simp only [mul_assoc]
  | Z =>
    exact ⟨i+1,j,k,by simp [second,z,pow_succ',mul_assoc]⟩
  | T | R => exact ⟨i,j,k,by simp [second]⟩

theorem dihedral_form (g : E) : ∃ i j : ℕ, dihedral g = r^i * t^j := by
  refine normal_form dihedral (fun w => ∃ i j : ℕ, w = r^i * t^j)
    ⟨0,0,by simp⟩ ?_ g
  rintro a _ ⟨i,j,rfl⟩
  rw [dihedral_gen]
  cases a with
  | T =>
    refine ⟨72*i,j+1,?_⟩
    change t * _ = _
    rw [← mul_assoc,tr,pow_succ' t,mul_assoc]
  | R => exact ⟨i+1,j,by simp [first,r,pow_succ',mul_assoc]⟩
  | X | Y | Z => exact ⟨i,j,by simp [first]⟩

theorem finite_powers (a : Letter) : (zpowers (gen a) : Set E).Finite := by
  obtain ⟨n,h⟩ := torsion a
  exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨n+1,Nat.succ_pos n,h⟩).finite_zpowers

instance finite_product : Finite product.range := by
  have a := (finite_powers R).mul (finite_powers T)
  have b := ((finite_powers Z).mul (finite_powers Y)).mul (finite_powers X)
  apply (a.prod b).subset
  rintro _ ⟨g,rfl⟩
  obtain ⟨i,j,h⟩ := dihedral_form g
  obtain ⟨l,m,n,k⟩ := heisenberg_form g
  exact ⟨⟨_,pow_mem (mem_zpowers _) i,_,pow_mem (mem_zpowers _) j,h.symm⟩,
    ⟨_,⟨_,pow_mem (mem_zpowers _) l,_,pow_mem (mem_zpowers _) m,rfl⟩,
      _,pow_mem (mem_zpowers _) n,k.symm⟩⟩

theorem seed_index : Seed.FiniteIndex := finiteIndex_ker product

end
end IU1077.Cap
