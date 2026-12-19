module
public import Zero8
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local

variable {I α : Type} {N K w : ℕ}

theorem chart_estimate {f : Space 1 → I → ℝ} (h : BoundedChart (order 1 w) f)
    {x y : Space 1} (hx : cube x) (hy : cube y)
    {δ : ℝ} (hd : 0 ≤ δ) (hn : near δ x y) (i : I) : |f y i - f x i| ≤ δ := by
  obtain ⟨D,hD,he,hb⟩ := h
  have hr : 0 < order 1 w := by unfold order; omega
  have hs := one_step (hD i) 0 (fun _ => hr) hx hy hn hd
    (B := 1) (fun j z hz _ => hb i _ (by
       intro l
       simp only [bump,Pi.zero_apply,zero_add]
       split <;> omega) z hz)
  simpa [he] using hs

/-- Sample separation in any output coordinate is enough. The estimate
uses the first derivative along each segment, including both endpoints. -/
theorem pack_curve [Fintype α] (hN : 0 < N)
    (g : Fin K → Space 1 → I → ℝ) (hg : ∀ i, BoundedChart (order 1 w) (g i))
    (v : α → I → ℝ) (hv : ∀ a, ∃ i x, cube x ∧ g i x = v a)
    (sep : ∀ a b, (∀ j, |v a j - v b j| < 1/(N:ℝ)) → a = b) :
    Fintype.card α ≤ K * (3*N) := by
  classical
  choose i x hx he using hv
  have hm : 0 < 3 * N := by omega
  choose c hc using fun a => center_cover hm (hx a)
  let code := fun a => (i a,c a)
  have hi : Function.Injective code := by
    intro a b hab
    obtain ⟨h1,h2⟩ := Prod.mk.inj hab
    apply sep a b
    intro j
    have hp := fun a => chart_estimate (hg (i a)) (center_mem hm (c a)) (hx a)
      (by positivity) (hc a) j
    have ha := hp a
    have hb := hp b
    rw [he a,h1,h2] at ha
    rw [he b] at hb
    have hlt : (↑(3*N) : ℝ)⁻¹ + (↑(3*N) : ℝ)⁻¹ < 1/(N:ℝ) := by
      push_cast
      have hn : 0 < (N:ℝ) := by positivity
      field_simp
      norm_num
    exact lt_of_le_of_lt ((abs_sub_le _ _ _).trans
      (add_le_add ha (by rw [abs_sub_comm];exact hb))) hlt
  simpa [Fintype.card_prod,Fintype.card_fun] using Fintype.card_le_of_injective code hi

theorem fine_mesh [Finite α] (f : α → ℝ) (hf : Function.Injective f) :
    ∃ N : ℕ, 0 < N ∧ ∀ a b, |f a - f b| < 1/(N:ℝ) → a = b := by
  obtain ⟨R,hR⟩ := Finite.bddAbove_range (fun z : α × α => |f z.1 - f z.2|⁻¹)
  obtain ⟨N,hN⟩ := exists_nat_gt (max R 0)
  have hn : 0 < (N:ℝ) := (le_max_right _ _).trans_lt hN
  refine ⟨N,by exact_mod_cast hn,fun a b hab => ?_⟩
  by_contra h
  have hh : 0 < |f a - f b| := abs_pos.mpr (sub_ne_zero.mpr (hf.ne h))
  have h1 : |f a - f b|⁻¹ < (N:ℝ) :=
    (hR (mem_range_self (a,b))).trans_lt ((le_max_left R 0).trans_lt hN)
  rw [← one_div,div_lt_iff₀ hh] at h1
  rw [lt_div_iff₀ hn] at hab
  linarith

theorem fin_mesh (i j : Fin N) (h : |(i.val:ℝ) / N - (j.val:ℝ) / N| < 1/(N:ℝ)) :
    i = j := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  rw [← sub_div,abs_div,abs_of_pos hn,div_lt_div_iff_of_pos_right hn,abs_lt] at h
  have h1 : i.val < j.val + 1 := by exact_mod_cast (show (i.val:ℝ) < j.val + 1 by linarith)
  have h2 : j.val < i.val + 1 := by exact_mod_cast (show (j.val:ℝ) < i.val + 1 by linarith)
  exact Fin.ext (by omega)

end EAC.ResultI.Count.HP.Local
end
