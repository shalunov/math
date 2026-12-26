import IU1077CosetGirth
set_option autoImplicit false
namespace IU1077.Cap.Development
open Subgroup
noncomputable section

theorem refl_ne (i : Slot) : a (refl i) ≠ 1 := by
  intro h
  have he := congrArg δ h
  rw [a_coords,map_one] at he
  contradiction

theorem vec_ne (i : Slot) : b (vec i) ≠ 1 := by
  have h : ∀ j : Slot, dir j ≠ 1 := by decide +kernel
  intro he
  apply h i
  rw [← b_dir,he,map_one]

theorem triple (i j k : Slot) :
    a (refl i)*(a (refl j)*(a (refl k)*(a (refl i)*(a (refl j)*a (refl k))))) = 1 := by
  let w := a (refl i)*(a (refl j)*a (refl k))
  have h : δ (w*w) = 1 := by
    simp only [w,map_mul,a_coords,DihedralGroup.sr_mul_sr,DihedralGroup.sr_mul_r,
      sub_self,DihedralGroup.r_zero]
  have hc := (δ_ker _).mp h
  simp only [w,a,t,r,map_mul,map_pow,dihedral_gen,first,mul_assoc] at hc
  simpa only [a,t,r,mul_assoc] using hc

theorem six : Segment A 0 6 1 := by
  have hv (i : Slot) : a (refl i) ∈ A i := mem_zpowers _
  have h := Segment.cons (hv 0) (refl_ne _) (by decide : (0:Slot) ≠ 1)
    (Segment.cons (hv 1) (refl_ne _) (by decide : (1:Slot) ≠ 2)
    (Segment.cons (hv 2) (refl_ne _) (by decide : (2:Slot) ≠ 0)
    (Segment.cons (hv 0) (refl_ne _) (by decide : (0:Slot) ≠ 1)
    (Segment.cons (hv 1) (refl_ne _) (by decide : (1:Slot) ≠ 2)
    (Segment.single (hv 2) (refl_ne _))))))
  rw [triple] at h
  exact h

theorem rectangle {I : Type} {P : I → Subgroup E} {i j : I} {g h : E}
    (hij : i ≠ j) (hg : g ∈ P i) (hh : h ∈ P j)
    (hn : g ≠ 1) (hm : h ≠ 1) (hc : Commute g h) : Segment P i 4 1 := by
  have hs := Segment.cons hg hn hij (Segment.cons hh hm hij.symm
    (Segment.cons (inv_mem hg) (inv_ne_one.mpr hn) hij
      (Segment.single (inv_mem hh) (inv_ne_one.mpr hm))))
  rw [← mul_assoc,← mul_assoc,hc.eq,mul_assoc h g, mul_inv_cancel,mul_one,mul_inv_cancel] at hs
  exact hs

theorem four : Segment B 3 4 1 := by
  apply rectangle (P := B) (i := 3) (j := 5) (by decide) (mem_zpowers (b (vec 3))) (mem_zpowers (b (vec 5)))
    (vec_ne 3) (vec_ne 5)
  change Commute (b Xc) (b Zc)
  rw [bx,bz]
  exact xz

theorem square (i : Slot) : Segment (C i) true 4 1 := by
  exact rectangle (P := C i) (i := true) (g := b (vec i)) (h := a (refl i)) (j := false) (by decide)
    (mem_zpowers (b (vec i))) (mem_zpowers (a (refl i)))
    (vec_ne i) (refl_ne i) (mixed (vec i, refl i) (paired i))


/-- At each c the link has the two families of cosets as its two
vertex classes, not the points together with both families. In the
subdivision (one extra vertex per edge) each original edge is doubled. -/
theorem disjoint (i : Slot) : A i ⊓ B i = ⊥ := by
  apply eq_bot_iff.mpr
  rintro g ⟨ha,hb⟩
  change g = 1
  by_contra hn
  have he : δ g = 1 := by
    obtain ⟨n,rfl⟩ := natural (by decide : 0 < 7) (line7 _ (List.get_mem lines i)) hb
    simp [b,x,y,z,onD]
  rw [a_nonzero ha hn,a_coords] at he
  contradiction

theorem c_subdivision (i : Slot) : LinkBound (C i) 4 := by
  intro j n g hs hn he
  cases hs with
  | single _ h => exact h he
  | @cons j k g h n hg ha hjk ht =>
    have hbot : C i j ⊓ C i k = ⊥ := by
      cases j <;> cases k <;> first | exact disjoint i | exact (inf_comm _ _).trans (disjoint i) | contradiction
    cases ht with
    | single hh _ =>
      have hm : g ∈ C i j ⊓ C i k := ⟨hg,by rw [eq_inv_of_mul_eq_one_left he]; exact (C i k).inv_mem hh⟩
      exact ha (by rwa [hbot,mem_bot] at hm)
    | @cons k l h z m hh hb hkl ht =>
      cases ht with
      | single hz _ =>
        have hjl : j = l := by cases j <;> cases k <;> cases l <;> first | rfl | contradiction
        subst l
        have he' : h = g⁻¹*z⁻¹ := by
          rw [← mul_assoc] at he
          rw [← eq_inv_of_mul_eq_one_left he,inv_mul_cancel_left]
        have hm : h ∈ C i j ⊓ C i k := ⟨by rw [he']; exact (C i j).mul_mem ((C i j).inv_mem hg) ((C i j).inv_mem hz),hh⟩
        exact hb (by rwa [hbot,mem_bot] at hm)
      | cons _ _ _ ht => have := segment_pos ht; omega

theorem local_girth : Girth A 12 ∧ Girth B 8 ∧ ∀ i, Girth (C i) 8 :=
  ⟨girth_of a_bound six,girth_of b_bound four,fun i => girth_of (c_subdivision i) (square i)⟩

end
end IU1077.Cap.Development
