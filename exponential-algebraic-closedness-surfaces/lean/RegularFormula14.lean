module
public import AllSurfaces14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Tame14
open Geo SurfaceCount Generic14 SurfaceSigns
variable {I α : Type} {b : Bool} {n : ℕ}

theorem everyV {U : Set (α → ℂ)} (P : α → Space n → Prop)
    (h : Form b (extra U n) (fun a => P a.1 (Local.readV a.2))) :
    Form b U (fun a => ∀ v, P a v) :=
  (exV (fun a v => ¬P a v) h.neg).neg.congr fun _ => not_exists_not

theorem boxTest {U : Set (α → ℂ)} {v w : α → Space n} {s : α → ℝ}
    (hv : V b U v) (hw : V b U w) (hs : T b U s) :
    Form b U (fun a => Local.box (v a) (w a) (s a)) :=
  Form.all _ fun i => close (hv i) (hw i) hs

def Tameness (b : Bool) := b = true → Local.Unary

theorem Tameness.scalar (h : Tameness b) : Scalar b := by
  cases b
  · exact scalar_false
  exact of_unary (h rfl)

theorem false_generic_cont {f : (I → ℝ) → Space n → ℝ} (hf : SliceGraph false f) (x) :
    ∀ᶠ z in residual (Space n), ContinuousAt (f x) z := by
  have H (l h : ℚ) : ∀ᶠ z in residual (Space n), ∀ᶠ w in 𝓝 z,
      f x w ∈ Ioo (l:ℝ) (h:ℝ) ↔ f x z ∈ Ioo (l:ℝ) (h:ℝ) := by
    apply generic_false
    apply plugValue hf (U := vars n) (x := fun _ => x) (z := fun z => z) (fun i => c (x i)) (fun i => .var ⟨i,rfl⟩)
      (fun _ y => y ∈ Ioo (l:ℝ) (h:ℝ))
    exact (lt (c l) (fresh false _)).conj (lt (fresh false _) (c h))
  filter_upwards [eventually_countable_forall.mpr (fun l => eventually_countable_forall.mpr (H l))] with z hz
  rw [Metric.continuousAt_iff]
  intro ε he
  obtain ⟨l,hl,hl'⟩ := exists_rat_btwn (show f x z - ε < f x z by linarith)
  obtain ⟨h,hh,hh'⟩ := exists_rat_btwn (show f x z < f x z + ε by linarith)
  have O : ∀ᶠ w in 𝓝 z, f x w ∈ Ioo (l:ℝ) (h:ℝ) := (hz l h).mono (fun w hw => hw.mpr ⟨hl',hh⟩)
  obtain ⟨d,hd,hD⟩ := Metric.mem_nhds_iff.mp O
  refine ⟨d,hd,fun w hw => ?_⟩
  obtain ⟨l',h'⟩ := hD hw
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem fail_empty (un : Tameness b) {f : (I → ℝ) → Space n → ℝ} (hf : SliceGraph b f) (x) :
    interior {z | ¬ ContinuousAt (f x) z} = ∅ := by
  cases b
  · exact interior_eq_empty_iff_dense_compl.mpr (by
      convert dense_of_mem_residual (false_generic_cont hf x) using 1
      ext z;simp)
  exact cont_fail_empty (un rfl) hf x

theorem dense_good (un : Tameness b) {F : (I → ℝ) → Set (Space n)} (hf : Format b F) (x)
    (he : interior (F x)ᶜ = ∅) : Dense (interior (F x)) := by
  cases b
  · have hh : Form false (vars n) (fun z => z ∈ F x) :=
      evalFormat hf (x := fun _ => x) (fun i => c (x i)) (fun i => .var ⟨i,rfl⟩)
    apply dense_of_mem_residual
    filter_upwards [generic_false hh] with z hz
    by_cases h : z ∈ F x
    · exact mem_interior_iff_mem_nhds.mpr (hz.mono fun w hw => hw.mpr h)
    have q : z ∈ interior (F x)ᶜ := mem_interior_iff_mem_nhds.mpr (hz.mono fun w hw hw' => h (hw.mp hw'))
    simp [he] at q
  exact dense_interior (un rfl) (fixed_def hf x) he
theorem cont_format {f : (I → ℝ) → Space n → ℝ} (hf : SliceGraph b f) :
    Format b (fun x => {z | ContinuousAt (f x) z}) := by
  apply format_of
  intro α U x z hx hz
  let Q (a : α) e d := 0 < d ∧ ∀ v : Space n, Local.box v (z a) d → dist (f (x a) v) (f (x a) (z a)) < e
  have H : Form b U (fun a => ∀ e, 0<e → ∃ d, Q a e d) := by
    apply allR
    refine imp (lt (c 0) (fresh b _)) ?_
    apply ex
    refine (lt (c 0) (fresh b _)).conj ?_
    apply everyV
    let T := extra (extra U 1) 1
    let hp : V b (extra T n) (fun a => x a.1.1.1) := fun i => old (w (w (hx i))) n
    let hq : V b (extra T n) (fun a => z a.1.1.1) := fun i => old (w (w (hz i))) n
    let hv := freshV b T n
    refine imp (boxTest hv hq (old (fresh b (extra U 1)) n)) ?_
    apply plugValue hf hp hv (fun a e => dist e (f (x a.1.1.1) (z a.1.1.1)) < Local.readV a.1.1.2 0)
    apply plugValue hf (wv hp) (wv hq) (fun a v => dist (Local.readV a.2 0) v < Local.readV a.1.1.1.2 0)
    exact close (w (fresh b _)) (fresh b _) (w (w (old (w (fresh b U)) n)))
  apply H.congr
  intro a
  change _ ↔ ContinuousAt (f (x a)) (z a)
  rw [Metric.continuousAt_iff]
  constructor
  · intro h e he
    obtain ⟨d,hd,hv⟩ := h e he
    exact ⟨d,hd,fun _ hv' => hv _ ((Local.box_iff hd).mpr hv')⟩
  intro h e he
  obtain ⟨d,hd,hv⟩ := h e he
  exact ⟨d,hd,fun _ hv' => hv ((Local.box_iff hd).mp hv')⟩

theorem interior_format {F : (I → ℝ) → Set (Space n)} (hF : Format b F) :
    Format b (fun x => interior (F x)) := by
  apply format_of
  intro α U x z hx hz
  let P (a : α) r := 0<r ∧ ∀ v : Space n, Local.box v (z a) r → v ∈ F (x a)
  have H : Form b U (fun a => ∃ r, P a r) := by
    apply ex P
    refine (lt (c 0) (fresh b _)).conj ?_
    apply everyV
    have hz' : V b (extra (extra U 1) n) (fun a => z a.1.1) := fun i => old (w (hz i)) n
    exact imp (boxTest (freshV b _ n) hz' (old (fresh b U) n))
      (evalFormat hF (x := fun a : (α × Point 1) × Point n => x a.1.1) (fun i => old (w (hx i)) n) (freshV b _ n))
  apply H.congr
  intro a
  rw [mem_interior_iff_mem_nhds,Metric.mem_nhds_iff]
  exact ⟨fun ⟨d,hd,h⟩ => ⟨d,hd,fun _ hv => h _ ((Local.box_iff hd).mpr hv)⟩,
    fun ⟨d,hd,h⟩ => ⟨d,hd,fun _ hv => h ((Local.box_iff hd).mp hv)⟩⟩

theorem locus_format {J : Type} [Fintype J] {f : J → (I → ℝ) → Space n → ℝ}
    (hf : ∀ j, SliceGraph b (f j)) : Format b (Generic14.locus f) := by
  apply format_of
  intro α U x z hx hz
  apply ((Form.all _ (fun j => evalFormat (interior_format (cont_format (hf j))) hx hz)).conj
    (Form.all _ (fun j => Form.all _ (fun i => evalFormat (interior_format (partial_good_form (hf j) i)) hx hz)))).congr
  intro a;simp [Generic14.locus]

theorem locusDense {J : Type} [Fintype J] [Fintype I] (u : Tameness b)
    {f : J → (I → ℝ) → Space n → ℝ} (hf : ∀ j, SliceGraph b (f j)) (x) :
    Dense (Generic14.locus f x) := by
  have hi (j : J) : Dense (interior {z | ContinuousAt (f j x) z}) :=
    dense_good u (cont_format (hf j)) x (fail_empty u (hf j) x)
  have hp (j : J) (i : Fin n) : Dense (interior {z | partialGood (f j) i x z}) :=
    dense_good u (partial_good_form (hf j) i) x
      (partial_fail_empty (u.scalar) (hf j) i x)
  exact (dense_iInter_of_isOpen (fun _ => isOpen_interior) hi).inter_of_isOpen_right
    (dense_iInter_of_isOpen (fun _ => isOpen_iInter_of_finite fun _ => isOpen_interior)
      (fun j => dense_iInter_of_isOpen (fun _ => isOpen_interior) (hp j)))
    (isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => isOpen_interior)

theorem smoothFormat (r : ℕ) {f : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph b f) :
    Format b (smoothLocus r f) := by
  induction r generalizing f with
  | zero => exact interior_format (cont_format hf)
  | succ k ih =>
    apply format_of
    intro α U x z hx hz
    apply ((evalFormat (locus_format (f := fun _ : Unit => f) (fun _ => hf)) hx hz).conj
      (Form.all _ (fun i : Fin 2 => evalFormat (ih (f := fun x => delta i (f x)) (deltaForm (f := f) hf i)) hx hz))).congr
    intro a;simp [smoothLocus]

theorem smoothDense [Fintype I] (u : Tameness b) (r : ℕ)
    {f : (I → ℝ) → Space 2 → ℝ} (hf : SliceGraph b f) (x) : Dense (smoothLocus r f x) := by
  induction r generalizing f with
  | zero => exact dense_good u (cont_format hf) x (fail_empty u hf x)
  | succ k ih =>
    exact (locusDense u (f := fun _ : Unit => f) (fun _ => hf) x).inter_of_isOpen_right
      (dense_iInter_of_isOpen (fun i : Fin 2 => smooth_open k (fun x => delta i (f x)) x)
        (fun i => ih (deltaForm hf i)))
      (isOpen_iInter_of_finite (fun i : Fin 2 => smooth_open k (fun x => delta i (f x)) x))


end EAC.ResultI.Count.HP.Uniform.Tame14
end
