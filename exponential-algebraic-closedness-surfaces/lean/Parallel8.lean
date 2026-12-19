module
public import Packing8
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Local

variable {m n w : ℕ} {P : Space m → ℝ → Prop}

def lines (j : Fin n) (S : Set ℝ) : Set (Space n) :=
  {v | ∀ i : {i : Fin n // i ≠ j}, v i.val ∈ S}

theorem lines_dim (j : Fin n) {S : Set ℝ} (hs : interior S = ∅) :
    DimLE 1 (lines j S) := by
  intro s
  obtain ⟨a,ha⟩ : ∃ a, s a ≠ j := by
    by_cases e : s 0 = j
    · exact ⟨1,fun h => (show (1 : Fin 2) ≠ 0 by decide) (s.injective (h.trans e.symm))⟩
    exact ⟨0,e⟩
  let T := (fun x : Space n => x ∘ s) '' lines j S
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  let f := fun t : ℝ => fun i => if i = a then t else z i
  have hc : Continuous f := by
    apply continuous_pi
    intro i
    by_cases e : i = a
    · simp only [f,e,ite_eq_left (rfl : a = a)]; exact continuous_id
    simpa [f,e] using (continuous_const : Continuous (fun _ : ℝ => z i))
  have sub : f ⁻¹' interior T ⊆ S := by
    intro t ht
    have hh : f t ∈ T := interior_subset ht
    obtain ⟨x,hx,he⟩ := hh
    have h : x (s a) = t := by simpa [f] using congrFun he a
    rw [← h]
    exact hx ⟨s a,ha⟩
  have he : f (z a) = z := by
    funext i
    by_cases e : i = a <;> simp [f,e]
  have hm : z a ∈ f ⁻¹' interior T := by rw [mem_preimage,he]; exact hz
  have h := interior_maximal sub (isOpen_interior.preimage hc) hm
  rw [hs] at h
  exact h

def parallelFamily (j : Fin n) (P : Space m → ℝ → Prop) :=
  {X | ∃ x, interior {t | P x t} = ∅ ∧ X = lines j {t | P x t}}

theorem lines_family (j : Fin n) (hp : Binary P) :
    Family true (parallelFamily j P) := by
  let V := joint (parameters (Fin m)) (vars n)
  have hx : Tuple V Prod.fst := fun i => .var (Or.inl ⟨_,⟨i,rfl⟩,rfl⟩)
  have hy : Tuple V Prod.snd := fun i => .var (Or.inr ⟨_,⟨i,rfl⟩,rfl⟩)
  refine ⟨Fin m,inferInstance,fun x => lines j {t | P x t},?_,?_⟩
  · apply Form.all
    intro i
    exact hp hx (hy i.val)
  rintro X ⟨x,_,rfl⟩
  exact ⟨x,rfl⟩

def linearFeature (w : ℕ) (j : Fin n) : Features n 1 (side 1 w) :=
  (fun _ => j,fun i => if i = 0 then ⟨1,by simp [side,mult]⟩
    else ⟨0,by unfold side; omega⟩)

theorem feature_value (w : ℕ) (j : Fin n) (H : ℝ) (x : Space n) :
    powers H x (linearFeature w j) = x j / H := by
  simp [linearFeature,powers,scaled,monomial,Fin.prod_univ_two]

/-- Just this subclass of the already needed one-dimensional image charts
forces scalar uniform finiteness. No Lipschitz hypothesis on the witness. -/
theorem unary_of_parallel {j a : Fin n} (ha : a ≠ j)
    (h : ∀ {m} {P : Space m → ℝ → Prop}, Binary P →
      ImageCharts 1 (order 1 w) (parallelFamily j P) (powers (p := 1) (b := side 1 w))) :
    Unary := by
  intro m P hp
  obtain ⟨K,hK⟩ := h hp
  refine ⟨K*3,fun x hx s hs => ?_⟩
  by_cases he : s.Nonempty
  · obtain ⟨t,ht,hmax⟩ := s.exists_max_image (fun y => |y|) he
    let H := |t|+1
    have hh : 0 < H := by unfold H; positivity
    obtain ⟨g,hg,hcov⟩ := hK _ ⟨x,hx,rfl⟩ H
    obtain ⟨N,hN,hsep⟩ := fine_mesh (fun u : s => u.val/H)
      (fun _ _ e => Subtype.ext ((div_left_inj' hh.ne').mp e))
    have hn : 0 < (N:ℝ) := by positivity
    let z := fun r : s × Fin N => fun i => if i = j then H*((r.2.val:ℝ)/N) else r.1.val
    let v : s × Fin N → Features n 1 (side 1 w) → ℝ := fun r => powers H (z r)
    have hv (r : s × Fin N) : ∃ i y, cube y ∧ g i y = v r := by
      have hb (i) : |z r i / H| ≤ 1 := by
        by_cases e : i = j
        · simp only [z,ite_eq_left e,mul_div_cancel_left₀ _ hh.ne']
          rw [abs_of_nonneg (by positivity)]
          exact (div_le_one hn).mpr (by exact_mod_cast r.2.isLt.le)
        simp only [z,ite_eq_right e,abs_div,abs_of_pos hh]
        exact (div_le_one hh).mpr ((hmax _ r.1.property).trans
          (le_add_of_nonneg_right zero_le_one))
      apply hcov (z r)
      · intro i
        simp only [z,ite_eq_right i.property]
        exact hs _ r.1.property
      intro i
      simp only [powers,scaled,monomial,Finset.abs_prod,abs_pow]
      apply Finset.prod_le_one₀ (fun _ _ => by positivity)
      exact fun _ _ => pow_le_one₀ (abs_nonneg _) (hb _)
    have sep (r b : s × Fin N) (he : ∀ i, |v r i - v b i| < 1/(N:ℝ)) : r = b := by
      have h1 := he (linearFeature w a)
      have h2 := he (linearFeature w j)
      simp only [v,feature_value,z,ite_eq_right ha] at h1
      simp only [v,feature_value,z,ite_true,mul_div_cancel_left₀ _ hh.ne'] at h2
      exact Prod.ext (hsep _ _ h1) (fin_mesh _ _ h2)
    have hle := pack_curve hN g hg v hv sep
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,← mul_assoc] at hle
    exact Nat.le_of_mul_le_mul_right hle hN
  simp [Finset.not_nonempty_iff_eq_empty.mp he]

theorem unary_of_one (hn : 2 ≤ n) (h : Parametrizes n w 1) : Unary := by
  let j : Fin n := ⟨0,by omega⟩
  let a : Fin n := ⟨1,by omega⟩
  apply unary_of_parallel (w := w) (a := a) (j := j) (by simp [a,j])
  intro m P hp
  apply h _ (lines_family j hp)
  rintro _ ⟨x,hx,rfl⟩
  exact lines_dim j hx

end EAC.ResultI.Count.HP.Local
end
