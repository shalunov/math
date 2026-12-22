module
public import TameClocks14
public import Pieces8
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Generic14
open SurfaceCount SurfaceSigns
variable {I α : Type} {n : ℕ} {b : Bool} {U : Set (α → ℂ)}

/-- Incorporates every free parameter, explicitly, into a fixed formula. -/
theorem format_of {F : (I → ℝ) → Set (Space n)}
    (h : ∀ {α : Type} {U : Set (α → ℂ)} {x : α → I → ℝ} {z : α → Space n},
      V b U x → V b U z → Form b U (fun a => z a ∈ F (x a))) : Format b F := by
  apply h (x := Prod.fst) (z := Prod.snd)
  · exact fun i => .var (.inl ⟨_,⟨i,rfl⟩,rfl⟩)
  exact fun i => .var (.inr ⟨_,⟨i,rfl⟩,rfl⟩)

theorem plugValue {f : (I → ℝ) → Space n → ℝ} (hf : SliceGraph b f)
    {x : α → I → ℝ} {z : α → Space n} (hx : V b U x) (hz : V b U z)
    (P : α → ℝ → Prop) (hp : Form b (extra U 1) (fun a => P a.1 (Local.readV a.2 0))) :
    Form b U (fun a => P a (f (x a) (z a))) := by
  apply (ex (fun a y => f (x a) (z a) = y ∧ P a y)
    ((hf (wv hx) (wv hz) (fresh b _)).conj hp)).congr
  exact fun _ => by simp

theorem continuous_form {f : (I → ℝ) → Space n → ℝ} (hf : SliceGraph true f) :
    Format true (fun x => {z | ContinuousAt (f x) z}) := by
  apply format_of
  intro α U x z hx hz
  let Q (a : α) e d := 0 < d ∧ ∀ v : Space n, Local.box v (z a) d → dist (f (x a) v) (f (x a) (z a)) < e
  have H : Form true U (fun a => ∀ e, 0<e → ∃ d, Q a e d) := by
    apply allR
    refine imp (lt (c 0) (fresh true _)) ?_
    apply ex
    refine (lt (c 0) (fresh true _)).conj ?_
    apply Local.allV
    let T := extra (extra U 1) 1
    let hp : V true (extra T n) (fun a => x a.1.1.1) := fun i => old (w (w (hx i))) n
    let hq : V true (extra T n) (fun a => z a.1.1.1) := fun i => old (w (w (hz i))) n
    let hv := freshV true T n
    refine imp (Local.box_form hv hq (old (fresh true (extra U 1)) n)) ?_
    apply plugValue hf hp hv (fun a e => dist e (f (x a.1.1.1) (z a.1.1.1)) < Local.readV a.1.1.2 0)
    apply plugValue hf (wv hp) (wv hq) (fun a v => dist (Local.readV a.2 0) v < Local.readV a.1.1.1.2 0)
    exact close (w (fresh true _)) (fresh true _) (w (w (old (w (fresh true U)) n)))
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

theorem fixed_def {F : (I → ℝ) → Set (Space n)} (hf : Format true F) (x : I → ℝ) :
    Local.Def (F x) := evalFormat hf (x := fun _ => x) (fun i => c (x i)) (Local.identity n)

theorem cont_fail_empty (u : Local.Unary) {f : (I → ℝ) → Space n → ℝ} (hf : SliceGraph true f) (x : I → ℝ) :
    interior {z | ¬ ContinuousAt (f x) z} = ∅ := by
  have hg : Local.Graph univ (f x) := by
    intro α U z v hz hv
    apply (hf (x := fun _ => x) (fun i => c (x i)) hz hv).congr
    intro a;simp
  have hu : Local.Def (univ : Set (Space n)) := by
    apply (Uniform.eq (c (b := true) (U := vars n) 0) (c 0)).congr
    simp
  have h := Local.failure_lower u hu hg (ambient _) (Function.Embedding.refl _)
  have ec : (fun z : Space n => z ∘ Function.Embedding.refl (Fin n)) = id := by rfl
  simpa only [ec,image_id,Local.failure,mem_univ,true_and,continuousWithinAt_univ] using h

def lineFun (f : (I → ℝ) → Space n → ℝ) (j : Fin n) (v : I ⊕ Fin n → ℝ) (t : ℝ) :=
  f (v ∘ Sum.inl) (Function.update (v ∘ Sum.inr) j t)

theorem line_form {f : (I → ℝ) → Space n → ℝ} (hf : SliceGraph b f) (j : Fin n) : MapR b (lineFun f j) := by
  intro α U v t y hv ht hy
  apply hf (x := fun a => v a ∘ Sum.inl) (fun i => hv (.inl i)) _ hy
  intro k
  by_cases he : k = j
  · subst k;simpa using ht
  simpa [Function.update_of_ne he] using hv (.inr k)

def partialGood (f : (I → ℝ) → Space n → ℝ) (j : Fin n) (x : I → ℝ) (z : Space n) :=
  DifferentiableAt ℝ (fun t => f x (Function.update z j t)) (z j)

theorem partial_good_form {f : (I → ℝ) → Space n → ℝ} (hf : SliceGraph b f) (j : Fin n) :
    Format b (fun x => {z | partialGood f j x z}) := by
  apply format_of
  intro α U x z hx hz
  exact MapR.smooth (F := lineFun f j) (line_form hf j) (x := fun a => Sum.elim (x a) (z a)) (fun i => by
    cases i with
    | inl k => exact hx k
    | inr k => exact hz k) (hz j)

theorem partial_fail_empty [Fintype I] (u : Scalar b) {f : (I → ℝ) → Space n → ℝ}
    (hf : SliceGraph b f) (j : Fin n) (x : I → ℝ) :
    interior {z | ¬ partialGood f j x z} = ∅ := by
  obtain ⟨K,hK⟩ := regular u (line_form hf j)
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨s,_,hs⟩ := hK (Sum.elim x z)
  have hc : Continuous (Function.update z j) := continuous_const.update j continuous_id
  have he : Function.update z j (z j) = z := Function.update_eq_self ..
  have O : ∀ᶠ t in 𝓝 (z j), ¬ partialGood f j x (Function.update z j t) :=
    (show ContinuousAt (Function.update z j) (z j) from hc.continuousAt).eventually
      (by rw [he]; exact mem_of_superset (isOpen_interior.mem_nhds hz) interior_subset)
  have fin : ∀ᶠ t in 𝓝 (z j), t ∈ s := by
    filter_upwards [O] with t ht
    by_contra hn
    apply ht
    have D := hs t hn
    change DifferentiableAt ℝ (fun q => f x (Function.update z j q)) t at D
    simpa [partialGood,Function.update_idem] using D
  have H : z j ∈ interior (s : Set ℝ) := mem_interior_iff_mem_nhds.mpr fin
  obtain ⟨a,d,had,sub⟩ := isOpen_interior.exists_Ioo_subset (show (interior (s : Set ℝ)).Nonempty from ⟨_,H⟩)
  exact Ioo_infinite had (s.finite_toSet.subset (sub.trans interior_subset))

end EAC.ResultI.Count.HP.Uniform.Generic14
end
