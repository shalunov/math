import IU1077OldNormalizer
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

variable {g w : L.Q} {C δ : ℕ} (hg : ¬ IsOfFinOrder g)
  (eq : zpowers w = axisGroup g) (hh : (metric L).FourPoint δ) (line : (metric L).LinearAxis w C)

variable {D : Type} [Group D] (f : L.Q →* D)

variable {B n : ℕ} (he : f.ker = normalClosure ({w^n} : Set L.Q))
    (hn : 2*(100*(B+(metric L).span w C δ+1)+100*(metric L).span w C δ)*(metric L).width δ < n)

include h hg eq hh line he hn

theorem old_lift (hf : Surjective f) {x : L.Q}
    (fin : IsOfFinOrder x) (b : ∀ t ∈ zpowers x, (metric L).d 1 t ≤ B)
    (ne : f x ≠ 1) : SelfNormal (f x) := by
  have nx : x ≠ 1 := fun e => ne (by rw [e,map_one])
  intro u hu
  obtain ⟨k,hk⟩ := mem_zpowers_iff.mp hu
  let y := x^k
  have c : f y * u = u * f x := by
    unfold y
    rw [map_zpow,hk,MulAut.conj_apply,inv_mul_cancel_right]
  obtain ⟨z,mem,m⟩ := (metric L).least_coset f hf u 1
  have e : f z = u := by
    rw [map_one,zpowers_one_eq_bot,mem_bot,inv_mul_eq_one] at mem
    exact mem.symm
  have eqz : y*z = z*x := by
    by_contra bad
    obtain ⟨a,ha,_⟩ := parallel_lift h hg eq hh line f he hn
      (b x (mem_zpowers _)) (b y (zpow_mem (mem_zpowers _) k)) mem m (by rw [e]; exact c) bad
    let t := MulAut.conj (z⁻¹*a)⁻¹
    have ht : t x ∈ zpowers w := by simpa only [t,MulAut.conj_apply,inv_inv] using ha
    exact inf_member (primitive_regular hg eq) ht
      (fun q => nx (t.injective (q.trans (map_one t).symm))) (t.toMonoidHom.isOfFinOrder fin)
  have l : z ∈ zpowers x := old_normalizer h nx fin z (by
    rw [MulAut.conj_apply,← eqz,mul_inv_cancel_right]
    exact zpow_mem (mem_zpowers _) _)
  obtain ⟨i,rfl⟩ := mem_zpowers_iff.mp l
  rw [← e,map_zpow]
  exact zpow_mem (mem_zpowers _) _

end
end IU1077.Cap.Filling
