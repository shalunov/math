import IU1077TransverseWord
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

include h hg eq hh line

theorem launch_transverse {t : L.Q} {M : ℕ}
    (m : (metric L).span w C δ ≤ M) (t0 : t ∉ zpowers w)
    (jump : 10*M < (metric L).proj w 1 1 t)
    (bound : ∀ a ∉ zpowers w, (metric L).proj w a 1 t ≤ M)
    (n K : ℕ) (hn : 2*(K+100*(metric L).span w C δ)*(metric L).width δ < n) :
    (spinning h hg eq hh line n K hn).Launch t M := by
  have aux {a} (e : wheel w n 1 = wheel w n a) : a ∈ track w 1 :=
    wheel_identifies h hg eq (by omega) e
  refine ⟨m,?_,jump,?_,?_⟩
  · intro e
    have ht : (1 : L.Q)⁻¹*t ∈ zpowers w := aux e
    exact t0 (by rwa [inv_one,one_mul] at ht)
  · intro a e
    exact bound a (fun ha => e (wheel_same w n (by
      change (1 : L.Q)⁻¹*a ∈ zpowers w; rwa [inv_one,one_mul])))
  intro a e x y
  change (metric L).proj w a x y = (metric L).proj w 1 x y
  rw [proj,proj,(metric L).foot_same _ (aux e),(metric L).foot_same _ (aux e)]

omit hh line in
/-- The same transverse word has infinite order in all sufficiently
deep fillings. No hyperbolicity of the quotient is used. -/
theorem survives_powers :
    ∃ (t : L.Q) (N : ℕ), ∀ n, N < n → ∀ i : ℕ, 0 < i →
      t^i ∉ normalClosure ({w^n} : Set L.Q) := by
  obtain ⟨d,hd⟩ := h.hyperbolic
  obtain ⟨c,hc⟩ := (metric L).linear_axis hd (primitive_regular hg eq)
  obtain ⟨t,M,m,t0,jump,bound⟩ := transverse h hg eq hd hc
  let K := (metric L).proj w 1 1 t + 4*M
  refine ⟨t,2*(K+100*(metric L).span w c d)*(metric L).width d,?_⟩
  intro n hn i hi bad
  let P := spinning h hg eq hd hc n K hn
  have l := launch_transverse h hg eq hd hc m t0 jump bound n K hn
  have ne : t^i ≠ 1 := by
    intro e
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    have r := (P.at_launch l k).2
    rw [e,P.zero] at r
    omega
  have sub : ({w^n} : Set L.Q) ⊆ P.R 1 := singleton_subset_iff.mpr (by
    change w^n ∈ wheel w n 1
    rw [wheel_origin]; exact mem_zpowers _)
  obtain ⟨a,ha⟩ := P.kernel_wide (metric L)
    (local_spinning h hg eq hd hc n K hn) _ sub _ bad ne
  exact ha.not_ge (P.flight l i 1 a (by rw [P.zero]; omega) (by rw [P.zero]; omega))

end
end IU1077.Cap.Filling
