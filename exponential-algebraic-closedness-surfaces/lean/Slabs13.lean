module
public import Atlas13
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform
variable {b : Bool} {I α : Type} {n r : ℕ} {U : Set (α → ℂ)}

open Geo
variable {K B N m : ℕ} {P : Space m → ℝ → Prop}

def slabs (P : Space m → ℝ → Prop) : Set (Set (Space 3)) :=
  {X | ∃ x H, interior {t | P x t} = ∅ ∧ 0 < H ∧
    X = {z | inBox z ∧ P x (z 0 * H)}}

theorem slab_family (hp : Local.Binary P) : Family true (slabs P) := by
  let W := joint (parameters (Option (Fin m))) (vars 3)
  have hx : V true W (fun z i => z.1 (some i)) :=
    fun i => .var (.inl ⟨_,⟨some i,rfl⟩,rfl⟩)
  have hH : T true W (fun z => z.1 none) := .var (.inl ⟨_,⟨none,rfl⟩,rfl⟩)
  have hy : V true W Prod.snd := fun i => .var (.inr ⟨_,⟨i,rfl⟩,rfl⟩)
  have ht : T true W (fun z => z.2 0 * z.1 none) := by
    simpa only [T,Complex.ofReal_mul] using (hy 0).mul hH
  refine ⟨Option (Fin m),inferInstance,fun z => {y | inBox y ∧ P (z ∘ some) (y 0 * z none)},
    (box_form hy).conj (hp (U := W) (x := fun z => z.1 ∘ some) hx ht),?_⟩
  rintro _ ⟨x,H,_,_,rfl⟩
  exact ⟨fun i => Option.elim i H x,rfl⟩

theorem slab_dim {X} (hx : X ∈ slabs P) : DimLE 2 X := by
  obtain ⟨x,H,he,hH,rfl⟩ := hx
  intro e
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective (α := Fin 3) e.injective 0
  let S := {z : Space 3 | inBox z ∧ P x (z 0 * H)}
  let A := (fun z : Space 3 => z ∘ e) '' S
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  let f := fun (t : ℝ) (i : Fin 3) => if i = j then t/H else y i
  have hc : Continuous f := by
    apply continuous_pi
    intro i
    by_cases hi : i = j <;> simp [f,hi] <;> fun_prop
  have sub : f ⁻¹' interior A ⊆ {t | P x t} := by
    intro t ht
    obtain ⟨z,hz,ez⟩ := (show f t ∈ A from interior_subset ht)
    have h0 : z 0 = t/H := by simpa [Function.comp_apply,hj,f] using congrFun ez j
    simpa [h0,hH.ne'] using hz.2
  have hfy : f (y j * H) = y := by
    funext i
    by_cases hi : i = j <;> simp [f,hi,hH.ne']
  have h := interior_maximal sub (isOpen_interior.preimage hc)
    (show y j * H ∈ f ⁻¹' interior A by rw [mem_preimage,hfy];exact hy)
  rw [he] at h
  exact h

theorem lip_two (hr : 0 < r) {f : Space 2 → ℝ} (h : JetBound r B f)
    {x y : Space 2} (hx : cube x) (hy : cube y)
    {δ : ℝ} (hn : near δ x y) (hδ : 0 ≤ δ) : |f y - f x| ≤ 2 * (δ * B) := by
  obtain ⟨_,D,hd,he,hb⟩ := h
  have H := one_step hd 0 (fun _ => hr) hx hy hn hδ (B := B) (fun j z hz _ => hb _ (by
    intro l
    simp only [bump,Pi.zero_apply,zero_add]
    split <;> omega) z hz)
  simpa [he] using H

theorem pack_two [Fintype I] (hn : 0 < N) (hr : 0 < r)
    {g : Fin K → Space 2 → Space 3}
    (hg : ∀ i j, JetBound r B (fun u => g i u j))
    (v : I → Space 3) (hv : ∀ a, ∃ i u, cube u ∧ g i u = v a)
    (hsep : ∀ a d, (∀ j, |v a j - v d j| < 1/(N:ℝ)) → a = d) :
    Fintype.card I ≤ K * ((4*B+1)*N)^2 := by
  classical
  choose i x hx he using hv
  let M := (4*B+1)*N
  have hm : 0 < M := by unfold M; positivity
  choose p hp using fun a => center_cover hm (hx a)
  have hi : Function.Injective (fun a => (i a,p a)) := by
    intro a d e
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
    apply hsep
    intro j
    have h := fun z => lip_two hr (hg (i z) j) (center_mem hm (p z)) (hx z) (hp z) (by positivity)
    have ha := h a
    have hd := h d
    rw [he a,h₁,h₂] at ha
    rw [he d] at hd
    have lt : 2*((M:ℝ)⁻¹*B) + 2*((M:ℝ)⁻¹*B) < 1/(N:ℝ) := by
      unfold M
      push_cast
      have hn' : (0:ℝ) < N := by positivity
      field_simp
      linarith
    exact lt_of_le_of_lt ((abs_sub_le _ _ _).trans
      (add_le_add ha (by rw [abs_sub_comm];exact hd))) lt
  simpa [M,Fintype.card_prod,Fintype.card_fun] using Fintype.card_le_of_injective _ hi

theorem unary_of_two (hr : 0 < r) (h : UnitCharts 3 2 r) : Local.Unary := by
  intro m P hp
  have hb : ∀ X ∈ slabs P, ∀ z ∈ X, inBox z := by
    rintro _ ⟨_,_,_,_,rfl⟩ z hz
    exact hz.1
  obtain ⟨K,B,hK⟩ := h _ (slab_family (P := P) hp) (fun _ hx => slab_dim hx) hb
  refine ⟨K*(4*B+1)^2,fun x hx s hs => ?_⟩
  by_cases he : s.Nonempty
  · obtain ⟨t,ht,hmax⟩ := s.exists_max_image (fun y => |y|) he
    let H := |t|+1
    have hh : 0 < H := by unfold H; positivity
    obtain ⟨g,hg,hcov⟩ := hK _ ⟨x,H,hx,hh,rfl⟩
    obtain ⟨N,hN,hsep⟩ := Local.fine_mesh (fun u : s => u.val/H)
      (fun _ _ e => Subtype.ext ((div_left_inj' hh.ne').mp e))
    have hn : 0 < (N:ℝ) := by positivity
    let v := fun z : ↥s × (Fin 2 → Fin N) => Local.put (z.1.val/H) (fun i => (z.2 i).val / (N:ℝ))
    have hv (z) : ∃ i u, cube u ∧ g i u = v z := by
      apply hcov
      constructor
      · intro j
        cases j using Fin.cases with
        | zero =>
          simp only [v,Local.put,Fin.cons_zero,abs_div,abs_of_pos hh]
          exact (div_le_one hh).mpr ((hmax _ z.1.property).trans
            (le_add_of_nonneg_right zero_le_one))
        | succ j =>
          simp only [v,Local.put,Fin.cons_succ]
          rw [abs_of_nonneg (by positivity)]
          exact (div_le_one hn).mpr (by exact_mod_cast (z.2 j).isLt.le)
      simpa [v,Local.put,hh.ne'] using hs _ z.1.property
    have sep (a d) (he : ∀ j, |v a j - v d j| < 1/(N:ℝ)) : a = d := by
      apply Prod.ext
      · exact hsep _ _ (he 0)
      exact funext fun i => Local.fin_mesh _ _ (he i.succ)
    have hh' := pack_two hN hr hg v hv sep
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
      mul_pow,← mul_assoc] at hh'
    exact Nat.le_of_mul_le_mul_right hh' (by positivity)
  simp [Finset.not_nonempty_iff_eq_empty.mp he]

end EAC.ResultI.Count.HP.Uniform
end
