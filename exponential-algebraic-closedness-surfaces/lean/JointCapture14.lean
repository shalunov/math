module
public import CaptureExceptional14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Capture14
open Geo SurfaceCount SurfaceSigns
variable {I J : Type} {r B : ℕ} [Fintype I] [Fintype J]

def best (h : J → (I → ℝ) → Space 2 → ℝ) (j : J) (x : I → ℝ) (t y : ℝ) :=
  unit t ∧ unit y ∧ ∀ k v, unit v → dx (h k x) t v ^ 2 ≤ 1 + dx (h j x) t y ^ 2

omit [Fintype I] in
theorem best_rel {h : J → (I → ℝ) → Space 2 → ℝ} (hf : ∀ k, SliceGraph false (h k)) (j : J) :
    Rel false (best h j) := by
  intro α U x t y hx ht hy
  refine (unit_form ht).conj ((unit_form hy).conj (Form.all _ fun k => ?_))
  apply allR
  refine imp (unit_form (fresh false _)) ?_
  apply plug_dx (hf k) (wv hx) (w ht) (fresh false _) (fun a v => v^2 ≤ 1+dx (h j (x a.1)) (t a.1) (y a.1)^2)
  apply plug_dx (hf j) (wv (wv hx)) (w (w ht)) (w (w hy)) (fun a v => (Local.readV a.2 0)^2 ≤ 1+v^2)
  apply (lt _ (sq_term (w (fresh false _)))).neg.congr (fun _ => not_lt)
  simpa only [T,Complex.ofReal_add] using (c (b := false) (U := _) 1).add (sq_term (fresh false _))

theorem best_exists [Nonempty J] (h : J → (I → ℝ) → Space 2 → ℝ) {x t} (ht : unit t)
    (hs : ∀ k, BddAbove (sizes (h k x) t)) : ∃ j y, best h j x t y := by
  classical
  let S := ⋃ j, sizes (h j x) t
  choose u hu using hs
  obtain ⟨C,hC⟩ := Finite.bddAbove_range u
  have hS : BddAbove S := ⟨C,fun z hz => by
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    exact (hu j hj).trans (hC (mem_range_self j))⟩
  have nS : S.Nonempty := ⟨_,mem_iUnion.mpr ⟨Classical.arbitrary J,1/2,by norm_num [unit],rfl⟩⟩
  obtain ⟨_,hm,he⟩ := exists_lt_of_lt_csSup nS (show sSup S - 1 < sSup S by linarith)
  obtain ⟨j,y,hy,rfl⟩ := mem_iUnion.mp hm
  refine ⟨j,y,ht,hy,fun k v hv => ?_⟩
  have b := le_csSup hS (show dx _ t v^2 ∈ S from mem_iUnion.mpr ⟨k,v,hv,rfl⟩)
  linarith

def Probes (r K B : ℕ) (h : J → Space 2 → ℝ) (M : ℝ) :=
  ∃ X : Fin K → ℕ → ℝ → ℝ, (∀ i, Profile r B (X i)) ∧
    ∀ t, unit t → ∃ i a, unit a ∧ X i 0 a = t ∧
      ∀ s, unit s → unit (X i 0 s) ∧ ∀ k v, unit v →
        |X i 1 s * dx (h k) (X i 0 s) v| ≤ B*(2+M)

theorem limited_best {h : J → (I → ℝ) → Space 2 → ℝ} (hf : ∀ k, SliceGraph false (h k)) {M : ℝ}
    (hb : ∀ k x t y, unit t → unit y → |h k x ![t,y]| ≤ 1)
    (hd : ∀ k x t y, unit t → unit y → DifferentiableAt ℝ (h k x) ![t,y])
    (hy : ∀ k x t y, unit t → unit y → |dy (h k x) t y| ≤ M) (hr : 0 < r) (j : J) :
    ∃ K B : ℕ, ∀ x, ∃ D : Fin K → Sheet r B 3, ∀ t, unit t → (∃ y, best h j x t y) →
      ∃ i a, unit a ∧ (D i).val 0 0 a = t ∧ ∀ s, unit s → unit ((D i).val 0 0 s) ∧
        ∀ k v, unit v → |(D i).val 0 1 s * dx (h k x) ((D i).val 0 0 s) v| ≤ B*(2+M) := by
  obtain ⟨K,B,H⟩ := marked_curves scalar_false (best_rel hf j) (hf j) (r := r)
    (fun x t y hp => ⟨abs_le.mpr ⟨by linarith [hp.1.1],hp.1.2.le⟩,
      abs_le.mpr ⟨by linarith [hp.2.1.1],hp.2.1.2.le⟩,hb j x t y hp.1 hp.2.1⟩)
  refine ⟨K,B,fun x => ?_⟩
  obtain ⟨D,hD⟩ := H x
  refine ⟨D,fun t ht ex => ?_⟩
  obtain ⟨i,a,ha,ea,hi⟩ := hD t ⟨ht.1.le,ht.2.le⟩ ex
  refine ⟨i,a,ha,ea,fun s hs => ?_⟩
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

theorem enum_small {P : ℝ → Prop} {K : ℕ} (h : Size P K) (hu : ∀ t, P t → unit t) :
    ∃ f : Fin K → ℝ, (∀ j, |f j| ≤ 1) ∧ ∀ t, P t → ∃ j, f j = t := by
  classical
  have finite : {x | P x}.Finite := by
    by_contra hf
    obtain ⟨s,hs,hc⟩ := Set.Infinite.exists_subset_card_eq hf (K+1)
    have := h s (fun _ hh => hs hh)
    omega
  let s := finite.toFinset
  have hc : s.card ≤ K := h s (by simp [s])
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := s) (β := Fin K) (by simpa using hc)
  let f := Function.extend e (fun t : s => t.val) (fun _ => 0)
  refine ⟨f,fun j => ?_,fun t ht => ?_⟩
  · by_cases hj : j ∈ Set.range e
    · obtain ⟨t,rfl⟩ := hj
      have ht := hu t (finite.mem_toFinset.mp t.2)
      simp only [f,e.injective.extend_apply]
      exact abs_le.mpr ⟨by linarith [ht.1],ht.2.le⟩
    rw [show f j = 0 from Function.extend_apply' _ _ _ hj];norm_num
  let t' : s := ⟨t,finite.mem_toFinset.mpr ht⟩
  exact ⟨e t',e.injective.extend_apply ..⟩

theorem joint [Nonempty J] {h : J → (I → ℝ) → Space 2 → ℝ} (hf : ∀ k, SliceGraph false (h k)) {M : ℝ}
    (hb : ∀ k x t y, unit t → unit y → |h k x ![t,y]| ≤ 1)
    (hd : ∀ k x t y, unit t → unit y → DifferentiableAt ℝ (h k x) ![t,y])
    (hy : ∀ k x t y, unit t → unit y → |dy (h k x) t y| ≤ M) (hr : 0 < r) :
    ∃ K B : ℕ, ∀ x, Probes r K B (fun k => h k x) M := by
  classical
  have hm : 0 ≤ M := (abs_nonneg _).trans (hy (Classical.arbitrary J) (fun _ => 0) (1/2) (1/2)
    (by norm_num [unit]) (by norm_num [unit]))
  choose num bound H using limited_best hf hb hd hy hr
  choose exc he using fun j => exceptional (hf j) (hb j) (hd j) (hy j)
  obtain ⟨B,hB⟩ := Finite.bddAbove_range bound
  let T := (Σ j, Fin (num j)) ⊕ (Σ j, Fin (exc j))
  let e := Fintype.equivFin T
  refine ⟨Fintype.card T,B,fun x => ?_⟩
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
    obtain ⟨i,a,ha,ea,allv⟩ := hD j t ht ⟨y,hy'⟩
    refine ⟨e (.inl ⟨j,i⟩),a,ha,?_,?_⟩ <;> simp only [e.symm_apply_apply]
    · exact ea
    intro s hs
    obtain ⟨us,hall⟩ := allv s hs
    exact ⟨us,fun k v hv => (hall k v hv).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hB (mem_range_self j)) (by linarith))⟩
  push_neg at good
  obtain ⟨j,hj⟩ := good
  obtain ⟨i,ei⟩ := hee j t ⟨ht,hj⟩
  refine ⟨e (.inr ⟨j,i⟩),1/2,by norm_num [unit],?_,?_⟩ <;> simp only [e.symm_apply_apply]
  · simpa [X] using ei
  simp [X,ei,ht,show 0 ≤ (B:ℝ)*(2+M) by positivity]
end EAC.ResultI.Count.HP.Uniform.Capture14
end
