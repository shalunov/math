module
public import JointClockBank14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Capture14
open Geo SurfaceCount SurfaceSigns Trace14
variable {I α J : Type} {b : Bool} {r : ℕ}
theorem marked_bank_if [Fintype I] (Good : (I → ℝ) → Prop) {R : (I → ℝ) → ℝ → ℝ → Prop} {f : (I → ℝ) → Space 2 → ℝ}
    (u : Scalar b) (hR : Rel b R) (hf : SliceGraph b f)
    (hbox : ∀ x, Good x → ∀ t y, R x t y → |t| ≤ 1 ∧ |y| ≤ 1 ∧ |f x ![t,y]| ≤ 1) (r : ℕ) :
    ∃ W : Set (Space 1 → Space 1), Catalogue b W ∧ (∀ c, scalarClock (fun _ => c) ∈ W) ∧
      ∃ K B : ℕ, ∀ x, Good x → ∃ Q : Fin K → Sheet r B 3,
      ∀ t ∈ Icc (0:ℝ) 1, (∃ y, R x t y) → ∃ i a, a ∈ Ioo (0:ℝ) 1 ∧ (Q i).val 0 0 a = t ∧ scalarClock ((Q i).val 0 0) ∈ W ∧
        ∀ s ∈ Ioo (0:ℝ) 1, let z := fun j => (Q i).val j 0 s
          R x (z 0) (z 1) ∧ f x ![z 0,z 1] = z 2 := by
  obtain ⟨g,hg,sel⟩ := sample u hR
  let G (x : I → ℝ) (t : ℝ) : Space 3 := ![t,g x t,f x ![t,g x t]]
  let P (x : I → ℝ) (t : ℝ) := R x t (g x t)
  obtain ⟨K,H⟩ := Trace14.uniform_curves (f := G) (P := P) u (mark_curve hf hg) (active_test hR hg) r
  refine ⟨clockFamily (walk G) 0,clock_catalogue (F := walk G) (walk_form (f := G) (mark_curve hf hg)) 0,fun c => Or.inl ⟨c,rfl⟩,K,speed 3,fun x good => ?_⟩
  obtain ⟨Q,hQ⟩ := H x (fun t ht j => by
    obtain ⟨h0,h1,h2⟩ := hbox x good t _ ht
    fin_cases j;exact h0;exact h1;exact h2)
  refine ⟨Q,fun t ht ⟨y,hy⟩ => ?_⟩
  have hv : P x t := sel x t ⟨y,abs_le.mp (hbox x good t y hy).2.1,hy⟩
  obtain ⟨i,a,ha,he,hi,recipe⟩ := hQ (G x t) ⟨t,ht,hv,rfl⟩
  refine ⟨i,a,ha,he 0,recipe_clock recipe 0,fun s hs => ?_⟩
  obtain ⟨w,_,hw,eqw⟩ := hi s hs
  change (fun z : Space 3 => R x (z 0) (z 1) ∧ f x ![z 0,z 1] = z 2) (fun j => (Q i).val j 0 s)
  rw [← eqw]
  exact ⟨hw,rfl⟩
theorem exceptional_if [Fintype I] (Good : (I → ℝ) → Prop) {h : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph false h)
    {M : ℝ} (hb : ∀ x, Good x → ∀ t y, unit t → unit y → |h x ![t,y]| ≤ 1)
    (hd : ∀ x, Good x → ∀ t y, unit t → unit y → DifferentiableAt ℝ (h x) ![t,y])
    (hy : ∀ x, Good x → ∀ t y, unit t → unit y → |dy (h x) t y| ≤ M) :
    ∃ K : ℕ, ∀ x, Good x → Size (fun t => unit t ∧ ¬ BddAbove (sizes (h x) t)) K := by
  classical
  let H (d : Option I → ℝ) := h (d ∘ some)
  have hH : SliceGraph false H := by
    intro α U d z y hm hz hy'
    exact hf (x := fun a => d a ∘ some) (fun i => hm (some i)) hz hy'
  obtain ⟨_,_,_,K,B,chart⟩ := marked_bank_if (fun d => Good (d ∘ some)) scalar_false (large_rel hf) (f := H) hH (r := 1)
    (fun d good t y hp => ⟨abs_le.mpr ⟨by linarith [hp.1.1],hp.1.2.le⟩,
      abs_le.mpr ⟨by linarith [hp.2.1.1],hp.2.1.2.le⟩,hb _ good _ _ hp.1 hp.2.1⟩)
  refine ⟨K,fun x good S hS => ?_⟩
  obtain ⟨δ,hδ,sep⟩ := separation S
  let C := B*(1+M)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hy x good (1/2) (1/2) (by norm_num [unit]) (by norm_num [unit]))
  have hC : 0 ≤ C := by dsimp [C];positivity
  let L := (2*C+1)/δ
  have hL : 0 < L := by dsimp [L];positivity
  have cutting : C < L*(δ/2) := by dsimp [L];field_simp;linarith
  let d := Exact14.field x L
  obtain ⟨D,hD⟩ := chart d good
  have get (t : S) : ∃ i a, unit a ∧ (D i).val 0 0 a = t.val ∧
      ∀ s, unit s → large h d ((D i).val 0 0 s) ((D i).val 1 0 s) ∧
          h x (HPt (D i) s) = (D i).val 2 0 s := by
    obtain ⟨ht,hh⟩ := hS t t.2
    have ex : ∃ y, large h d t y := by
      by_contra hn
      apply hh
      refine ⟨L^2,?_⟩
      rintro _ ⟨y,hy,rfl⟩
      exact le_of_not_gt (fun e => hn ⟨y,ht,hy,e⟩)
    obtain ⟨i,a,ha,ea,_,HH⟩ := hD t ⟨ht.1.le,ht.2.le⟩ ex
    exact ⟨i,a,ha,ea,HH⟩
  choose i a ha ea hi using get
  have inj : Function.Injective i := by
    intro t u eqi
    by_contra hneq
    let D' := D (i t)
    have bound (s) (hs : unit s) : |D'.val 0 1 s| ≤ δ/2 := by
      obtain ⟨⟨ht,hv,largeval⟩,_⟩ := hi t s hs
      change L^2 < dx (h x) (D'.val 0 0 s) (D'.val 1 0 s)^2 at largeval
      let v := dx (h x) (D'.val 0 0 s) (D'.val 1 0 s)
      have large' : L < |v| := by nlinarith only [largeval,sq_abs v,abs_nonneg v,hL]
      have bd := capture_bound D' (by decide) (h x) hs (hd _ good _ _ ht hv) (fun z hz => (hi t z hz).2)
        (hy _ good _ _ ht hv)
      rw [abs_mul] at bd
      change |D'.val 0 1 s| * |v| ≤ C at bd
      by_contra! hn
      nlinarith [mul_le_mul_of_nonneg_left large'.le (abs_nonneg (D'.val 0 1 s)),
        mul_lt_mul_of_pos_right hn hL]
    have deriv (s : ℝ) (hs : unit s) : HasDerivAt (D'.val 0 0) (D'.val 0 1 s) s :=
      (D'.2 0).diff 0 (by decide) s ⟨hs.1,hs.2.trans (by norm_num)⟩
    have H := (convex_Ioo (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun s hs => (deriv s hs).differentiableAt)
      (fun s hs => (by rw [(deriv s hs).deriv, Real.norm_eq_abs];exact bound s hs : ‖_root_.deriv _ s‖ ≤ δ/2))
      (ha t) (ha u)
    have et : D'.val 0 0 (a t) = t.val := ea t
    have eu : D'.val 0 0 (a u) = u.val := by dsimp [D'];rw [eqi];exact ea u
    rw [et,eu,Real.norm_eq_abs,Real.norm_eq_abs] at H
    have hab : |a u-a t| ≤ 1 := abs_le.mpr ⟨by linarith [(ha u).1,(ha t).2],
      by linarith [(ha u).2,(ha t).1]⟩
    have hl := sep u u.2 t t.2 (fun e => hneq (Subtype.ext e.symm))
    linarith [mul_le_mul_of_nonneg_left hab (show 0 ≤ δ/2 by positivity)]
  simpa using Fintype.card_le_of_injective i inj
variable [Fintype I] [Fintype J]
theorem bank_best_if (Good : (I → ℝ) → Prop) {h : J → (I → ℝ) → Space 2 → ℝ} (hf : ∀ k, SliceGraph false (h k)) {M : ℝ}
    (hb : ∀ k x, Good x → ∀ t y, unit t → unit y → |h k x ![t,y]| ≤ 1)
    (hd : ∀ k x, Good x → ∀ t y, unit t → unit y → DifferentiableAt ℝ (h k x) ![t,y])
    (hy : ∀ k x, Good x → ∀ t y, unit t → unit y → |dy (h k x) t y| ≤ M) (hr : 0 < r) (j : J) :
    ∃ W : Set (Space 1 → Space 1), Catalogue false W ∧ (∀ c, scalarClock (fun _ => c) ∈ W) ∧
      ∃ K B : ℕ, ∀ x, Good x → ∃ D : Fin K → Sheet r B 3, ∀ t, unit t → (∃ y, best h j x t y) →
      ∃ i a, unit a ∧ (D i).val 0 0 a = t ∧ scalarClock ((D i).val 0 0) ∈ W ∧ ∀ s, unit s → unit ((D i).val 0 0 s) ∧
        ∀ k v, unit v → |(D i).val 0 1 s * dx (h k x) ((D i).val 0 0 s) v| ≤ B*(2+M) := by
  obtain ⟨W,hw,cw,K,B,H⟩ := marked_bank_if Good scalar_false (best_rel hf j) (hf j) (r := r)
    (fun x good t y hp => ⟨abs_le.mpr ⟨by linarith [hp.1.1],hp.1.2.le⟩,
      abs_le.mpr ⟨by linarith [hp.2.1.1],hp.2.1.2.le⟩,hb j x good t y hp.1 hp.2.1⟩)
  refine ⟨W,hw,cw,K,B,fun x good => ?_⟩
  obtain ⟨D,hD⟩ := H x good
  refine ⟨D,fun t ht ex => ?_⟩
  obtain ⟨i,a,ha,ea,mem,hi⟩ := hD t ⟨ht.1.le,ht.2.le⟩ ex
  refine ⟨i,a,ha,ea,mem,fun s hs => ?_⟩
  have hp := (hi s hs).1
  refine ⟨hp.1,fun k v hv => ?_⟩
  have bd := capture_bound (D i) hr (h j x) hs (hd j _ good _ _ hp.1 hp.2.1)
    (fun z hz => (hi z hz).2) (hy j _ good _ _ hp.1 hp.2.1)
  let v₀ := dx (h j x) ((D i).val 0 0 s) ((D i).val 1 0 s)
  let v₁ := dx (h k x) ((D i).val 0 0 s) v
  have hc : v₁^2 ≤ 1 + v₀^2 := hp.2.2 k v hv
  have ha' : |v₁| ≤ 1+|v₀| := by nlinarith [sq_abs v₁,sq_abs v₀,abs_nonneg v₁,abs_nonneg v₀]
  rw [abs_mul] at bd ⊢
  have hm := mul_le_mul_of_nonneg_left ha' (abs_nonneg ((D i).val 0 1 s))
  have sl := ((D i).2 0).slope s ⟨hs.1,hs.2.trans (by norm_num)⟩
  dsimp [v₀,v₁] at hm
  linarith only [hm,bd,sl]


theorem joint_catalogue_if [Nonempty J] (Good : (I → ℝ) → Prop) {h : J → (I → ℝ) → Space 2 → ℝ} (hf : ∀ k, SliceGraph false (h k)) {M : ℝ} (hm : 0 ≤ M)
    (hb : ∀ k x, Good x → ∀ t y, unit t → unit y → |h k x ![t,y]| ≤ 1)
    (hd : ∀ k x, Good x → ∀ t y, unit t → unit y → DifferentiableAt ℝ (h k x) ![t,y])
    (hy : ∀ k x, Good x → ∀ t y, unit t → unit y → |dy (h k x) t y| ≤ M) (hr : 0 < r) :
    ∃ W : Set (Space 1 → Space 1), Catalogue false W ∧ ∃ K B : ℕ, ∀ x, Good x → ProbesWith W r K B (fun k => h k x) M := by
  classical
  choose W hW cW num bound H using bank_best_if Good hf hb hd hy hr
  choose exc he using fun j => exceptional_if Good (hf j) (hb j) (hd j) (hy j)
  obtain ⟨B,hB⟩ := Finite.bddAbove_range bound
  let T := (Σ j, Fin (num j)) ⊕ (Σ j, Fin (exc j))
  let e := Fintype.equivFin T
  refine ⟨{g | ∃ j, g ∈ W j},finite_union W hW,Fintype.card T,B,fun x goodP => ?_⟩
  choose D hD using fun j => H j x goodP
  choose c hc hee using fun j => enum_small (he j x goodP) (fun _ ht => ht.1)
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
  simp [X,ei,ht,show 0 ≤ (B:ℝ)*(2+M) by positivity]end EAC.ResultI.Count.HP.Uniform.Capture14
end
