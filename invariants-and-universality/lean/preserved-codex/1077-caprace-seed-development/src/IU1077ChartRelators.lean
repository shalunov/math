import IU1077ChartGlue
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
open scoped commutatorElement
namespace Route
open Letter

def paths : Letter → Based
  | X => viaB x
  | Y => viaB y
  | Z => viaB z
  | T => viaA t
  | R => viaA r

/- Check the original mixed words, with their original negative
exponents, on the path classes in the two vertex groups. -/
set_option maxHeartbeats 1400000 in
theorem paths_relations : ∀ R ∈ rels, FreeGroup.lift paths R = 1 := by
  apply (eval_words _).mpr
  simp only [FreeGroup.lift_apply_of,words,paths,List.forall_mem_cons]
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := local_rels
  refine ⟨by rw [← map_pow,h₁,map_one],by rw [← map_pow,h₂,map_one],
    by rw [← map_commutatorElement,h₃,mul_inv_cancel],
    by rw [← map_commutatorElement,h₄,map_one],by rw [← map_commutatorElement,h₅,map_one],
    by rw [← map_pow,h₆,map_one],by rw [← map_pow,h₇,map_one],
    by rw [← map_mul,← map_mul,← map_mul,h₈,map_one],?_⟩
  have h : ∀ p ∈ lines.zip refls, ⁅viaB (b p.1),viaA (a p.2)⁆ = 1 := by
    simp only [lines,refls,List.zip_cons_cons,List.zip_nil_left,List.forall_mem_cons,
      commutatorElement_eq_one_iff_mul_comm]
    exact ⟨mixed_image 0,mixed_image 1,mixed_image 2,mixed_image 3,mixed_image 4,
      mixed_image 5,mixed_image 6,mixed_image 7,mixed_image 8,by simp⟩
  simp only [lines,refls,List.zip_cons_cons,List.zip_nil_left,List.forall_mem_cons,
    a,pow_zero,mul_one,pow_one] at h
  simp only [← map_zpow,← map_pow,← map_inv,← map_mul]
  have ix : x⁻¹ = x^6 := inv_eq_of_mul_eq_one_left (by rw [← pow_succ,h₁])
  have iz : z⁻¹ = z^6 := inv_eq_of_mul_eq_one_left (by rw [← pow_succ,z7])
  rw [ix,iz,
    show x^(-2:ℤ) = x^5 from negative h₁ 2 5 rfl,
    show x^(-3:ℤ) = x^4 from negative h₁ 3 4 rfl,
    show z^(-3:ℤ) = z^4 from negative z7 3 4 rfl,
    show z^(-2:ℤ) = z^5 from negative z7 2 5 rfl,
    show r^(-34:ℤ) = r^39 from negative r73 34 39 rfl,
    show r^(-32:ℤ) = r^41 from negative r73 32 41 rfl,
    show r^(-29:ℤ) = r^44 from negative r73 29 44 rfl,
    show r^(-25:ℤ) = r^48 from negative r73 25 48 rfl,
    show r^(-19:ℤ) = r^54 from negative r73 19 54 rfl,
    show r^(-11:ℤ) = r^62 from negative r73 11 62 rfl]
  simp only [← bx,← byc,← bz,← b_pow,b_mul]
  obtain ⟨p,q,r,s,t,u,v,w,z,_⟩ := h
  exact ⟨p,q,r,s,t,u,v,w,z,by simp⟩

def develop : E →* Based := PresentedGroup.toGroup (f := paths) paths_relations

theorem develop_gen (i : Letter) : develop (gen i) = paths i := PresentedGroup.toGroup.of _

theorem end_develop : endHom.comp develop = MonoidHom.id E := by
  apply PresentedGroup.ext
  intro i
  change endHom (develop (gen i)) = gen i
  rw [develop_gen]
  have ha (g : E) : endHom (viaA g) = dihedral g := end_vertex .a ⟨_,g,rfl⟩
  have hb (g : E) : endHom (viaB g) = heisenberg g := end_vertex .b ⟨_,g,rfl⟩
  cases i <;> simp [paths,ha,hb,x,y,z,t,r,first,second]

end Route
end
end IU1077.Cap.Development
