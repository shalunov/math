module
public import PreparedClocks14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Capture14
open Geo SurfaceCount SurfaceSigns Trace14
variable {I α J : Type} {b : Bool} {r : ℕ}
theorem tame_large_rel {h : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph b h) :
    Rel b (large h) := by
  intro α U d t y hd ht hy
  refine (unit_form ht).conj ((unit_form hy).conj ?_)
  apply plug_dx hf (x := fun a => d a ∘ some) (fun i => hd (some i)) ht hy
    (fun a v => d a none ^ 2 < v ^ 2)
  exact lt (sq_term (w (hd none))) (sq_term (fresh b U))

theorem tame_best_rel [Fintype J] {h : J → (I → ℝ) → Space 2 → ℝ} (hf : ∀ k, SliceGraph b (h k)) (j : J) :
    Rel b (best h j) := by
  intro α U x t y hx ht hy
  refine (unit_form ht).conj ((unit_form hy).conj (Form.all _ fun k => ?_))
  apply allR
  refine imp (unit_form (fresh b _)) ?_
  apply plug_dx (hf k) (wv hx) (w ht) (fresh b _) (fun a v => v^2 ≤ 1+dx (h j (x a.1)) (t a.1) (y a.1)^2)
  apply plug_dx (hf j) (wv (wv hx)) (w (w ht)) (w (w hy)) (fun a v => (Local.readV a.2 0)^2 ≤ 1+v^2)
  apply (lt _ (sq_term (w (fresh b _)))).neg.congr (fun _ => not_lt)
  simpa only [T,Complex.ofReal_add] using (c (b := b) (U := _) 1).add (sq_term (fresh b _))

theorem tame_exceptional [Fintype I] (u : Scalar b) (Good : (I → ℝ) → Prop) {h : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph b h)
    {M : ℝ} (hb : ∀ x, Good x → ∀ t y, unit t → unit y → |h x ![t,y]| ≤ 1)
    (hd : ∀ x, Good x → ∀ t y, unit t → unit y → DifferentiableAt ℝ (h x) ![t,y])
    (hy : ∀ x, Good x → ∀ t y, unit t → unit y → |dy (h x) t y| ≤ M) :
    ∃ K : ℕ, ∀ x, Good x → Size (fun t => unit t ∧ ¬ BddAbove (sizes (h x) t)) K := by
  classical
  let H (d : Option I → ℝ) := h (d ∘ some)
  have hH : SliceGraph b H := by
    intro α U d z y hm hz hy'
    exact hf (x := fun a => d a ∘ some) (fun i => hm (some i)) hz hy'
  obtain ⟨_,_,_,K,B,chart⟩ := marked_bank_if (fun d => Good (d ∘ some)) u (tame_large_rel hf) (f := H) hH (r := 1)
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
theorem tame_bank_best (u : Scalar b) (Good : (I → ℝ) → Prop) {h : J → (I → ℝ) → Space 2 → ℝ} (hf : ∀ k, SliceGraph b (h k)) {M : ℝ}
    (hb : ∀ k x, Good x → ∀ t y, unit t → unit y → |h k x ![t,y]| ≤ 1)
    (hd : ∀ k x, Good x → ∀ t y, unit t → unit y → DifferentiableAt ℝ (h k x) ![t,y])
    (hy : ∀ k x, Good x → ∀ t y, unit t → unit y → |dy (h k x) t y| ≤ M) (hr : 0 < r) (j : J) :
    ∃ W : Set (Space 1 → Space 1), Catalogue b W ∧ (∀ c, scalarClock (fun _ => c) ∈ W) ∧
      ∃ K B : ℕ, ∀ x, Good x → ∃ D : Fin K → Sheet r B 3, ∀ t, unit t → (∃ y, best h j x t y) →
      ∃ i a, unit a ∧ (D i).val 0 0 a = t ∧ scalarClock ((D i).val 0 0) ∈ W ∧ ∀ s, unit s → unit ((D i).val 0 0 s) ∧
        ∀ k v, unit v → |(D i).val 0 1 s * dx (h k x) ((D i).val 0 0 s) v| ≤ B*(2+M) := by
  obtain ⟨W,hw,cw,K,B,H⟩ := marked_bank_if Good u (tame_best_rel hf j) (hf j) (r := r)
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


theorem tame_joint_catalogue [Nonempty J] (u : Scalar b) (Good : (I → ℝ) → Prop) {h : J → (I → ℝ) → Space 2 → ℝ} (hf : ∀ k, SliceGraph b (h k)) {M : ℝ} (hm : 0 ≤ M)
    (hb : ∀ k x, Good x → ∀ t y, unit t → unit y → |h k x ![t,y]| ≤ 1)
    (hd : ∀ k x, Good x → ∀ t y, unit t → unit y → DifferentiableAt ℝ (h k x) ![t,y])
    (hy : ∀ k x, Good x → ∀ t y, unit t → unit y → |dy (h k x) t y| ≤ M) (hr : 0 < r) :
    ∃ W : Set (Space 1 → Space 1), Catalogue b W ∧ ∃ K B : ℕ, ∀ x, Good x → ProbesWith W r K B (fun k => h k x) M := by
  classical
  choose W hW cW num bound H using tame_bank_best u Good hf hb hd hy hr
  choose exc he using fun j => tame_exceptional u Good (hf j) (hb j) (hd j) (hy j)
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
  simp [X,ei,ht,show 0 ≤ (B:ℝ)*(2+M) by positivity]

omit [Fintype I] in
theorem tame_normalized_form {h : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph b h) (A : ℕ) :
    SliceGraph b (fun x u => h x u / (A+1:ℝ)) := by
  intro α U x z y hx hz hy
  apply (hf hx hz (Ruled.mul_term hy (c (A+1:ℝ)))).congr
  exact fun a => (div_eq_iff (by positivity : (A:ℝ)+1 ≠ 0)).symm

theorem tame_uniform_clocks [Nonempty J] (u : Scalar b) (Good : (I→ℝ) → Prop) {h : J → (I → ℝ) → Space 2 → ℝ}
    (hf : ∀ k, SliceGraph b (h k)) (A M r : ℕ)
    (hb : ∀ k x, Good x → ∀ t y, unit t → unit y → |h k x ![t,y]| ≤ A)
    (hd : ∀ k x, Good x → ∀ t y, unit t → unit y → DifferentiableAt ℝ (h k x) ![t,y])
    (hy : ∀ k x, Good x → ∀ t y, unit t → unit y → |dy (h k x) t y| ≤ M) :
    ∃ W : Set (Space 1 → Space 1), Catalogue b W ∧ ∃ K C : ℕ, ∀ x, Good x →
      SmoothProbes W r K C (fun k => h k x) := by
  let R := r+1
  let f (k : J) (x : I → ℝ) (u : Space 2) := h k x u / (A+1:ℝ)
  have pp : 0 < (A:ℝ)+1 := by positivity
  have f₀ (k x) (good : Good x) (t y) (hu : unit t) (hv : unit y) : |f k x ![t,y]| ≤ 1 := by
    change |h k x ![t,y] / ((A:ℝ)+1)| ≤ 1
    rw [abs_div,abs_of_pos pp,div_le_iff₀ pp,one_mul]
    linarith [hb k x good t y hu hv]
  have fd (k x) (good : Good x) (t y) (hu : unit t) (hv : unit y) : DifferentiableAt ℝ (f k x) ![t,y] := by
    change DifferentiableAt ℝ (fun z => h k x z / ((A:ℝ)+1)) _
    simp only [div_eq_mul_inv]
    exact (hd k x good t y hu hv).mul (differentiableAt_const _)
  have fb (k x) (good : Good x) (t y) (hu : unit t) (hv : unit y) : |dy (f k x) t y| ≤ M := by
    change |delta 1 (fun z => h k x z / (A+1:ℝ)) _| ≤ _
    rw [normalized_delta,abs_div,abs_of_pos pp,div_le_iff₀ pp]
    have hh : (0:ℝ) ≤ (M:ℝ)*A := by positivity
    exact (hy k x good t y hu hv).trans (by nlinarith)
  obtain ⟨W,hW,K,B,H⟩ := tame_joint_catalogue u Good (h := f) (M := (M:ℝ)) (fun k => tame_normalized_form (hf k) A) (Nat.cast_nonneg M)
    f₀ fd fb (r := R) (by omega)
  obtain ⟨C,hC⟩ := Finite.bddAbove_range (fun i : Fin (r+1) => 1+major R B i.val 0 0)
  let L := R*(B*(2+M)*(A+1))
  refine ⟨powered R W,power_catalogue hW _,K,max C L,fun x good => ?_⟩
  obtain ⟨X,hX,hc⟩ := H x good
  let Y (i : Fin K) (s : ℝ) := X i 0 (s^R)
  refine ⟨Y,?_,?_⟩
  · intro i t ht
    refine ⟨?_,fun a ha => ?_⟩
    · have hh := (clock_contDiff (hX i) (k := 0) (a := r) (by omega)).contDiffAt (isOpen_Ioo.mem_nhds ht)
      simpa [flow,Y] using hh
    have he := VerticalPower14.actual_flow (hX i) (k := a) (by omega) ht
    change |iteratedDeriv a (fun z => X i 0 (z^R)) t| ≤ _
    rw [he]
    have bound : 1+major R B a 0 0 ≤ max C L := (hC (mem_range_self (⟨a,by omega⟩ : Fin (r+1)))).trans (Nat.le_max_left C L)
    exact (full_bound (hX i) (by omega) ht a (by omega)).trans (by exact_mod_cast bound)
  intro t ht
  obtain ⟨i,a,ha,et,hw,hi⟩ := hc t ht
  obtain ⟨u,hu,eu⟩ := power_onto (r := R) (by omega) ha
  refine ⟨i,u,hu,by change X i 0 (u^R) = t; rw [eu,et],⟨scalarClock (X i 0),hw,rfl⟩,?_⟩
  intro s hs
  have hu' : unit (s^R) := pow_open (by omega) hs
  obtain ⟨hu,hv⟩ := hi _ hu'
  refine ⟨hu,fun k v hv' => ?_⟩
  have e := hv k v hv'
  change |X i 1 (s^R) * delta 0 (fun z => h k x z / (A+1:ℝ)) ![X i 0 (s^R),v]| ≤ _ at e
  rw [normalized_delta,← mul_div_assoc,abs_div,abs_of_pos pp,div_le_iff₀ pp] at e
  have hp : HasDerivAt (Y i) (X i 1 (s^R) * (R*s^(R-1))) s :=
    by
      have hd' := (hX i).diff 0 (by omega) _ ⟨hu'.1,hu'.2.trans (by norm_num)⟩
      have hh := hd'.comp (h := fun z : ℝ => z^R) s (hasDerivAt_pow R s)
      exact hh
  rw [hp.deriv]
  change |(X i 1 (s^R) * ((R:ℝ)*s^(R-1))) * dx (h k x) (X i 0 (s^R)) v| ≤ _
  rw [show ∀ a b c : ℝ, (a*b)*c = b*(a*c) by intros;ring,abs_mul,abs_mul,Nat.abs_cast R,
    abs_of_nonneg (pow_nonneg hs.1.le _)]
  have powb : s^(R-1) ≤ 1 := pow_le_one₀ hs.1.le hs.2.le
  have b := mul_le_mul (mul_le_mul_of_nonneg_left powb (Nat.cast_nonneg R)) e
    (abs_nonneg _) (by positivity)
  have le : (L:ℝ) ≤ (max C L:ℕ) := by exact_mod_cast Nat.le_max_right C L
  exact (by simpa [L,Nat.cast_mul,Nat.cast_add,Nat.cast_one,dx] using b :
    _ ≤ (L:ℝ)).trans le
end EAC.ResultI.Count.HP.Uniform.Capture14
end
