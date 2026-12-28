import IU1077SpinGrowth
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {K : ℕ} (P : Spin G K)

variable (W : Alphabet G) (b : P.LocalBound W)
include b

theorem absorbs (a : G) {r : G} (hr : r ∈ P.R a) : ∃ n, r ∈ P.wind W n := by
  obtain ⟨n,hn⟩ := W.exhaust r
  refine ⟨n,?_⟩
  by_cases e : r = 1
  · rw [e]; exact one_mem _
  by_contra t
  have small := (P.wind_control W b n).2 (fun h : P.R a ≤ P.wind W n => t (h hr))
    (field_one W _ n) (base_field W _ _ hn)
  have p := P.large hr e 1
  rw [mul_one] at p
  omega

theorem kernel_wide (S : Set G) (hs : S ⊆ P.R 1) : P.Wide (normalClosure S) := by
  have le : normalClosure S ≤ ⨆ n, P.wind W n := by
    apply (closure_le _).mpr
    intro x hx
    obtain ⟨v,hv,cv⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨g,rfl⟩ := isConj_iff.mp cv
    obtain ⟨n,hn⟩ := P.absorbs W b _ (P.moved g (hs hv))
    exact (le_iSup (P.wind W) n) hn
  intro g hg ne
  obtain ⟨n,hn⟩ := (mem_iSup_of_directed (P.wind_mono W).directed_le).mp (le hg)
  exact (P.wind_control W b n).1 g hn ne

theorem kernel_displacement (S : Set G) (hs : S ⊆ P.R 1) (x : G)
    {g : G} (hg : g ∈ normalClosure S) (ne : g ≠ 1) : ∃ a, K < P.d a x (g*x) := by
  have hr : x⁻¹*g*x ∈ normalClosure S := by
    simpa only [inv_inv] using (normalClosure_normal (s := S)).conj_mem g hg x⁻¹
  have nz : x⁻¹*g*x ≠ 1 := by
    intro e
    have he := congrArg (fun z => x*z*x⁻¹) e
    exact ne (by simpa [mul_assoc] using he)
  obtain ⟨a,h⟩ := P.kernel_wide W b S hs _ hr nz
  exact ⟨x*a,by simpa only [mul_one,← mul_assoc,mul_inv_cancel,one_mul]
    using (h.trans_eq (P.left x a 1 (x⁻¹*g*x)).symm)⟩

end
end IU1077.Spin
