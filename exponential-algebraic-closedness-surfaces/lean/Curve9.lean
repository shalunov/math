module
public import Power9
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Geo
variable {r B n : ℕ}

def CurveAtlas (n r : ℕ) :=
  ∀ A : Set (Set (Space n)), Family true A → (∀ X ∈ A, DimLE 1 X) →
    (∀ X ∈ A, ∀ x ∈ X, inBox x) →
    ∃ K B : ℕ, ∀ X ∈ A, ∃ D : Fin K → Fin n → ℕ → ℝ → ℝ,
      (∀ i j, Profile r B (D i j)) ∧
      ∀ x ∈ X, ∃ i t, t ∈ Ioo (0:ℝ) 1 ∧ ∀ j, D i j 0 t = x j

theorem power_onto (hr : 0 < r) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    ∃ t ∈ Ioo (0:ℝ) 1, t^r = x := by
  let y := x ^ ((r:ℝ)⁻¹)
  have he : y^r = x := Real.rpow_inv_natCast_pow hx.1.le hr.ne'
  refine ⟨y,⟨Real.rpow_pos_of_pos hx.1 _,?_⟩,he⟩
  by_contra! h
  exact hx.2.not_ge (he ▸ one_le_pow₀ h)

theorem profile_jet (hr : 0 < r) (B : ℕ) :
    ∃ C : ℕ, ∀ D, Profile r B D →
      JetBound r C (fun u : Space 1 => D 0 ((u 0)^r)) := by
  obtain ⟨C,hC⟩ := Finite.bddAbove_range (fun i : Fin (r+1) => 1 + major r B i.val 0 0)
  refine ⟨C,fun D h => ⟨fun u hu => h.value _ (pow_open hr (hu 0)),
    fun a u => flow r D (a 0) 0 0 (u 0),?_,?_,?_⟩⟩
  · intro a ha x y hx hy t ht
    have hd : HasDerivAt (fun v => mix x y v 0) (y 0 - x 0) t := by
      simpa [mix] using (((hasDerivAt_id' t).mul_const (y 0 - x 0)).const_add (x 0))
    have he := (flow_deriv h (segment hx hy ht 0) (a 0) 0 0 (by simpa using ha 0)).comp t hd
    simpa [Fin.sum_univ_one,bump,mul_comm,Function.comp_def] using he
  · funext x
    simp [flow]
  intro a ha x hx
  have h' : 1 + major r B (a 0) 0 0 ≤ C := hC (mem_range_self (⟨a 0,Nat.lt_succ_of_le (ha 0)⟩ : Fin (r+1)))
  exact (full_bound h hr (hx 0) _ (ha 0)).trans (by exact_mod_cast h')

theorem curve_charts (hr : 0 < r) (h : CurveAtlas n r) : UnitCharts n 1 r := by
  intro A hA hd hb
  obtain ⟨K,B,hK⟩ := h _ hA hd hb
  obtain ⟨C,hC⟩ := profile_jet hr B
  refine ⟨K,C,fun X hx => ?_⟩
  obtain ⟨D,hD,hcov⟩ := hK X hx
  refine ⟨fun i u j => D i j 0 ((u 0)^r),fun i j => hC _ (hD i j),?_⟩
  intro x h
  obtain ⟨i,t,ht,he⟩ := hcov x h
  obtain ⟨v,hv,rfl⟩ := power_onto hr ht
  exact ⟨i,fun _ => v,fun _ => hv,funext he⟩

end EAC.ResultI.Count.HP.Geo
end
