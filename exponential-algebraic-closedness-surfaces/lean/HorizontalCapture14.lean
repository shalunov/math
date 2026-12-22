module
public import CaptureSelector14
public import FirstSlope14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Capture14
open Geo SurfaceCount SurfaceSigns
variable {I α : Type} {U : Set (α → ℂ)} {b : Bool} {r B : ℕ}

def unit (t : ℝ) := t ∈ Ioo (0:ℝ) 1
theorem unit_form {s : α → ℝ} (hs : T b U s) : Form b U (fun a => unit (s a)) :=
  (lt (c 0) hs).conj (lt hs (c 1))
def dx (h : Space 2 → ℝ) (t y : ℝ) := delta 0 h ![t,y]
def dy (h : Space 2 → ℝ) (t y : ℝ) := delta 1 h ![t,y]
def sizes (h : Space 2 → ℝ) (t : ℝ) := (fun y => dx h t y ^ 2) '' {y | unit y}
def peak (h : (I → ℝ) → Space 2 → ℝ) (x : I → ℝ) (t y : ℝ) :=
  unit t ∧ unit y ∧ ∀ v, unit v → dx (h x) t v ^ 2 ≤ 1 + dx (h x) t y ^ 2

theorem plug_dx {h : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph b h) {x : α → I → ℝ} {t y : α → ℝ}
    (hx : V b U x) (ht : T b U t) (hy : T b U y) (P : α → ℝ → Prop)
    (hp : Form b (extra U 1) (fun a => P a.1 (Local.readV a.2 0))) :
    Form b U (fun a => P a (dx (h (x a)) (t a) (y a))) := by
  apply (ex (fun a v => dx (h (x a)) (t a) (y a) = v ∧ P a v)
    (((deltaForm (f := h) hf 0) (wv hx) (pair_terms (w ht) (w hy)) (fresh b U)).conj hp)).congr
  exact fun _ => by simp [dx]

theorem sq_term {t : α → ℝ} (ht : T b U t) : T b U (fun a => t a ^ 2) := by
  simpa only [T,pow_two,Complex.ofReal_mul] using ht.mul ht

theorem peak_rel {h : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph b h) : Rel b (peak h) := by
  intro α U x t y hx ht hy
  refine (unit_form ht).conj ((unit_form hy).conj ?_)
  apply allR
  refine imp (unit_form (fresh b _)) ?_
  apply plug_dx hf (wv hx) (w ht) (fresh b _) (fun a v => v^2 ≤ 1 + dx (h (x a.1)) (t a.1) (y a.1)^2)
  apply plug_dx hf (wv (wv hx)) (w (w ht)) (w (w hy)) (fun a v => (Local.readV a.2 0)^2 ≤ 1+v^2)
  apply (lt _ (sq_term (w (fresh b _)))).neg.congr (fun _ => not_lt)
  simpa only [T,Complex.ofReal_add] using (c (b := b) (U := _) 1).add (sq_term (fresh b _))

theorem peak_exists {h : (I → ℝ) → Space 2 → ℝ} {x t} (ht : unit t) (hs : BddAbove (sizes (h x) t)) :
    ∃ y, peak h x t y := by
  let S := sizes (h x) t
  have ne : S.Nonempty := ⟨_,1/2,by norm_num [unit],rfl⟩
  obtain ⟨_,⟨y,hy,rfl⟩,h⟩ := exists_lt_of_lt_csSup ne (show sSup S-1 < sSup S by linarith)
  refine ⟨y,ht,hy,fun v hv => ?_⟩
  have hh := le_csSup hs (show dx _ t v^2 ∈ S from ⟨v,hv,rfl⟩)
  linarith

def HPt (D : Sheet r B 3) (s : ℝ) : Space 2 := ![D.val 0 0 s,D.val 1 0 s]

theorem marked_chain (D : Sheet r B 3) (hr : 0 < r) (h : Space 2 → ℝ) {s : ℝ} (hs : unit s)
    (hd : DifferentiableAt ℝ h (HPt D s)) (eqh : ∀ a, unit a → h (HPt D a) = D.val 2 0 a) :
    D.val 0 1 s * dx h (D.val 0 0 s) (D.val 1 0 s) +
      D.val 1 1 s * dy h (D.val 0 0 s) (D.val 1 0 s) = D.val 2 1 s := by
  have hs' : s ∈ Ioo (0:ℝ) 2 := ⟨hs.1,hs.2.trans (by norm_num)⟩
  have h₀ (j : Fin 3) : HasDerivAt (D.val j 0) (D.val j 1 s) s := (D.2 j).diff 0 hr s hs'
  let V : Space 2 := ![D.val 0 1 s,D.val 1 1 s]
  have ht : HasDerivAt (HPt D) V s := hasDerivAt_pi.mpr (by intro j;fin_cases j;exact h₀ 0;exact h₀ 1)
  have E : (fun a => D.val 2 0 a) =ᶠ[𝓝 s] h ∘ HPt D :=
    by filter_upwards [Ioo_mem_nhds hs.1 hs.2] with a ha; exact (eqh a ha).symm
  have he := (hd.hasFDerivAt.comp_hasDerivAt s ht).congr_of_eventuallyEq E
  have he' := he.unique (h₀ 2)
  rw [Slope14.linear_expand,Fin.sum_univ_two] at he'
  change D.val 0 1 s * delta 0 h (HPt D s) + D.val 1 1 s * delta 1 h (HPt D s) = _
  rw [delta_eq_part hd,delta_eq_part hd]
  exact he'

theorem capture_bound (D : Sheet r B 3) (hr : 0 < r) (h : Space 2 → ℝ) {M : ℝ}
    {s : ℝ} (hs : unit s)
    (hd : DifferentiableAt ℝ h (HPt D s)) (eqh : ∀ a, unit a → h (HPt D a) = D.val 2 0 a)
    (hy : |dy h (D.val 0 0 s) (D.val 1 0 s)| ≤ M) :
    |D.val 0 1 s * dx h (D.val 0 0 s) (D.val 1 0 s)| ≤ B*(1+M) := by
  have he := marked_chain D hr h hs hd eqh
  have hs' : s ∈ Ioo (0:ℝ) 2 := ⟨hs.1,hs.2.trans (by norm_num)⟩
  have H := abs_sub (D.val 2 1 s) (D.val 1 1 s * dy h (D.val 0 0 s) (D.val 1 0 s))
  rw [abs_mul] at H
  rw [show D.val 0 1 s*dx h (D.val 0 0 s) (D.val 1 0 s) = D.val 2 1 s-D.val 1 1 s*dy h (D.val 0 0 s) (D.val 1 0 s) by linarith only [he]]
  refine H.trans ?_
  have b := mul_le_mul ((D.2 1).slope s hs') hy (abs_nonneg _) (Nat.cast_nonneg B)
  linarith [(D.2 2).slope s hs']

/-- First genuine parameter-derivative capture over finite-supremum fibers of a
definable family. The actual horizontal derivative is controlled uniformly at
every vertical argument after one horizontal-only reparametrization. -/
theorem peak_charts [Fintype I] {h : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph false h)
    {M : ℝ} (hb : ∀ x t y, unit t → unit y → |h x ![t,y]| ≤ 1)
    (hd : ∀ x t y, unit t → unit y → DifferentiableAt ℝ (h x) ![t,y])
    (hy : ∀ x t y, unit t → unit y → |dy (h x) t y| ≤ M) (hr : 0 < r) :
    ∃ K B : ℕ, ∀ x, ∃ D : Fin K → Sheet r B 3, ∀ t, unit t → BddAbove (sizes (h x) t) →
      ∃ i a, unit a ∧ (D i).val 0 0 a = t ∧ ∀ s, unit s → unit ((D i).val 0 0 s) ∧
        ∀ v, unit v → |(D i).val 0 1 s * dx (h x) ((D i).val 0 0 s) v| ≤ B*(2+M) := by
  obtain ⟨K,B,H⟩ := marked_curves scalar_false (peak_rel hf) hf (r := r)
    (fun x t y hp => ⟨abs_le.mpr ⟨by linarith [hp.1.1],hp.1.2.le⟩,
      abs_le.mpr ⟨by linarith [hp.2.1.1],hp.2.1.2.le⟩,hb x t y hp.1 hp.2.1⟩)
  refine ⟨K,B,fun x => ?_⟩
  obtain ⟨D,hD⟩ := H x
  refine ⟨D,fun t ht hs => ?_⟩
  obtain ⟨i,a,ha,ea,hi⟩ := hD t ⟨ht.1.le,ht.2.le⟩ (peak_exists ht hs)
  refine ⟨i,a,ha,ea,fun s hs => ?_⟩
  have hp := (hi s hs).1
  refine ⟨hp.1,fun v hv => ?_⟩
  have bd := capture_bound (D i) hr (h x) hs (hd _ _ _ hp.1 hp.2.1)
    (fun z hz => (hi z hz).2) (hy _ _ _ hp.1 hp.2.1)
  let v₀ := dx (h x) ((D i).val 0 0 s) ((D i).val 1 0 s)
  let v₁ := dx (h x) ((D i).val 0 0 s) v
  have hc : v₁^2 ≤ 1 + v₀^2 := hp.2.2 v hv
  have ha' : |v₁| ≤ 1+|v₀| := by
    nlinarith [sq_abs v₁,sq_abs v₀,abs_nonneg v₁,abs_nonneg v₀]
  rw [abs_mul] at bd ⊢
  have hm := mul_le_mul_of_nonneg_left ha' (abs_nonneg ((D i).val 0 1 s))
  have sl := ((D i).2 0).slope s ⟨hs.1,hs.2.trans (by norm_num)⟩
  dsimp [v₀,v₁] at hm
  linarith only [hm,bd,sl]
end EAC.ResultI.Count.HP.Uniform.Capture14
end
