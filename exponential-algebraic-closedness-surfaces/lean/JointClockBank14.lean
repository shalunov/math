module
public import CaptureBank14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Capture14
open Geo SurfaceCount SurfaceSigns Trace14
variable {I J : Type} {r B : ℕ} [Fintype I] [Fintype J]
def ProbesWith (W : Set (Space 1 → Space 1)) (r K B : ℕ) (h : J → Space 2 → ℝ) (M : ℝ) :=
  ∃ X : Fin K → ℕ → ℝ → ℝ, (∀ i, Profile r B (X i)) ∧
    ∀ t, unit t → ∃ i a, unit a ∧ X i 0 a = t ∧ scalarClock (X i 0) ∈ W ∧
      ∀ s, unit s → unit (X i 0 s) ∧ ∀ k v, unit v →
        |X i 1 s * dx (h k) (X i 0 s) v| ≤ B*(2+M)

theorem bank_best {h : J → (I → ℝ) → Space 2 → ℝ} (hf : ∀ k, SliceGraph false (h k)) {M : ℝ}
    (hb : ∀ k x t y, unit t → unit y → |h k x ![t,y]| ≤ 1)
    (hd : ∀ k x t y, unit t → unit y → DifferentiableAt ℝ (h k x) ![t,y])
    (hy : ∀ k x t y, unit t → unit y → |dy (h k x) t y| ≤ M) (hr : 0 < r) (j : J) :
    ∃ W : Set (Space 1 → Space 1), Catalogue false W ∧ (∀ c, scalarClock (fun _ => c) ∈ W) ∧
      ∃ K B : ℕ, ∀ x, ∃ D : Fin K → Sheet r B 3, ∀ t, unit t → (∃ y, best h j x t y) →
      ∃ i a, unit a ∧ (D i).val 0 0 a = t ∧ scalarClock ((D i).val 0 0) ∈ W ∧ ∀ s, unit s → unit ((D i).val 0 0 s) ∧
        ∀ k v, unit v → |(D i).val 0 1 s * dx (h k x) ((D i).val 0 0 s) v| ≤ B*(2+M) := by
  obtain ⟨W,hw,cw,K,B,H⟩ := marked_bank scalar_false (best_rel hf j) (hf j) (r := r)
    (fun x t y hp => ⟨abs_le.mpr ⟨by linarith [hp.1.1],hp.1.2.le⟩,
      abs_le.mpr ⟨by linarith [hp.2.1.1],hp.2.1.2.le⟩,hb j x t y hp.1 hp.2.1⟩)
  refine ⟨W,hw,cw,K,B,fun x => ?_⟩
  obtain ⟨D,hD⟩ := H x
  refine ⟨D,fun t ht ex => ?_⟩
  obtain ⟨i,a,ha,ea,mem,hi⟩ := hD t ⟨ht.1.le,ht.2.le⟩ ex
  refine ⟨i,a,ha,ea,mem,fun s hs => ?_⟩
  have hp := (hi s hs).1
  refine ⟨hp.1,fun k v hv => ?_⟩
  have bd := capture_bound (D i) hr (h j x) hs (hd j _ _ _ hp.1 hp.2.1)
    (fun z hz => (hi z hz).2) (hy j _ _ _ hp.1 hp.2.1)
  let v₀ := dx (h j x) ((D i).val 0 0 s) ((D i).val 1 0 s)
  let v₁ := dx (h k x) ((D i).val 0 0 s) v
  have hc : v₁^2 ≤ 1 + v₀^2 := hp.2.2 k v hv
  have ha' : |v₁| ≤ 1+|v₀| := by nlinarith [sq_abs v₁,sq_abs v₀,abs_nonneg v₁,abs_nonneg v₀]
  rw [abs_mul] at bd ⊢
  have hm := mul_le_mul_of_nonneg_left ha' (abs_nonneg ((D i).val 0 1 s))
  have sl := ((D i).2 0).slope s ⟨hs.1,hs.2.trans (by norm_num)⟩
  dsimp [v₀,v₁] at hm
  linarith only [hm,bd,sl]

theorem joint_catalogue [Nonempty J] {h : J → (I → ℝ) → Space 2 → ℝ} (hf : ∀ k, SliceGraph false (h k)) {M : ℝ}
    (hb : ∀ k x t y, unit t → unit y → |h k x ![t,y]| ≤ 1)
    (hd : ∀ k x t y, unit t → unit y → DifferentiableAt ℝ (h k x) ![t,y])
    (hy : ∀ k x t y, unit t → unit y → |dy (h k x) t y| ≤ M) (hr : 0 < r) :
    ∃ W : Set (Space 1 → Space 1), Catalogue false W ∧ ∃ K B : ℕ, ∀ x, ProbesWith W r K B (fun k => h k x) M := by
  classical
  have hm : 0 ≤ M := (abs_nonneg _).trans (hy (Classical.arbitrary J) (fun _ => 0) (1/2) (1/2)
    (by norm_num [unit]) (by norm_num [unit]))
  choose W hW cW num bound H using bank_best hf hb hd hy hr
  choose exc he using fun j => exceptional (hf j) (hb j) (hd j) (hy j)
  obtain ⟨B,hB⟩ := Finite.bddAbove_range bound
  let T := (Σ j, Fin (num j)) ⊕ (Σ j, Fin (exc j))
  let e := Fintype.equivFin T
  refine ⟨{g | ∃ j, g ∈ W j},finite_union W hW,Fintype.card T,B,fun x => ?_⟩
  choose D hD using fun j => H j x
  choose c hc hee using fun j => enum_small (he j x) (fun _ ht => ht.1)
  let X : T → ℕ → ℝ → ℝ := Sum.elim (fun z => (D z.1 z.2).val 0)
    (fun z k _ => if k=0 then c z.1 z.2 else 0)
  refine ⟨fun i => X (e.symm i),?_,?_⟩
  · intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    simp only [e.symm_apply_apply]
    cases j with
    | inl a =>
      have H' := (D a.1 a.2).2 0
      change Profile r B _
      exact { H' with slope := fun t ht => (H'.slope t ht).trans (by exact_mod_cast hB (mem_range_self a.1)) }
    | inr a =>
      exact (constant r B (fun _ : Fin 1 => c a.1 a.2) (fun _ => hc _ _) |>.2 0)
  intro t ht
  by_cases good : ∀ j, BddAbove (sizes (h j x) t)
  · obtain ⟨j,y,hy'⟩ := best_exists h ht good
    obtain ⟨i,a,ha,ea,mem,allv⟩ := hD j t ht ⟨y,hy'⟩
    refine ⟨e (.inl ⟨j,i⟩),a,ha,?_,?_,?_⟩ <;> simp only [e.symm_apply_apply]
    · exact ea
    · exact ⟨j,mem⟩
    intro s hs
    obtain ⟨us,hall⟩ := allv s hs
    exact ⟨us,fun k v hv => (hall k v hv).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hB (mem_range_self j)) (by linarith))⟩
  push Not at good
  obtain ⟨j,hj⟩ := good
  obtain ⟨i,ei⟩ := hee j t ⟨ht,hj⟩
  refine ⟨e (.inr ⟨j,i⟩),1/2,by norm_num [unit],?_,?_,?_⟩ <;> simp only [e.symm_apply_apply]
  · simpa [X] using ei
  · exact ⟨j,by simpa [X] using cW j (c j i)⟩
  simp [X,ei,ht,show 0 ≤ (B:ℝ)*(2+M) by positivity]
end EAC.ResultI.Count.HP.Uniform.Capture14
end
