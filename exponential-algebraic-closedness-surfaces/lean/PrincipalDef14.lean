module
public import PrincipalLogReal14
@[expose] public section
noncomputable section
open Set Function FirstOrder
namespace EAC.ResultI.Count.HP.Local.Real14
variable {α β : Type} {f g : (α→ℝ)→ℝ} {z w : (α→ℝ)→ℂ} {P Q : (α→ℝ)→Prop}
theorem dp_and (h : DP P) (k : DP Q) : DP (fun v => P v ∧ Q v) := h.inter k
theorem dp_or (h : DP P) (k : DP Q) : DP (fun v => P v ∨ Q v) := h.union k
theorem dp_not (h : DP P) : DP (fun v => ¬P v) := h.compl
theorem dp_congr (h : DP P) (e : ∀z, P z ↔ Q z) : DP Q := by
  have ee : P=Q := funext fun z => propext (e z)
  exact ee ▸ h
theorem df_add (h : DF f) (k : DF g) : DF (fun v => f v+g v) := df_bin .plus h k
theorem df_mul (h : DF f) (k : DF g) : DF (fun v => f v*g v) := df_bin .times h k
theorem df_sub (h : DF f) (k : DF g) : DF (fun v => f v-g v) := df_bin .minus h k
theorem df_inv (h : DF f) : DF (fun v => (f v)⁻¹) := df_un .inv h
theorem df_div (h : DF f) (k : DF g) : DF (fun v => f v/g v) := df_mul h (df_inv k)
theorem df_reindex (h : DF f) (e : α→β) : DF (fun v => f (v ∘ e)) := by
  unfold DF DefinableFun at *
  exact h.preimage_comp (Option.map e)
theorem dc_reindex (h : DC z) (e : α→β) : DC (fun v => z (v∘e)) :=
  ⟨df_reindex h.1 e,df_reindex h.2 e⟩
theorem dc_const (c : ℂ) : DC (fun _ : α→ℝ => c) := ⟨df_const _,df_const _⟩
theorem dc_real (h : DC z) : DC (fun v => ((z v).re : ℂ)) := ⟨h.1,df_const 0⟩
theorem dc_add (h : DC z) (k : DC w) : DC (fun v => z v + w v) := ⟨df_add h.1 k.1,df_add h.2 k.2⟩
theorem dc_mul (h : DC z) (k : DC w) : DC (fun v => z v*w v) :=
  ⟨by simpa only [Complex.mul_re] using df_sub (df_mul h.1 k.1) (df_mul h.2 k.2),
   by simpa only [Complex.mul_im] using df_add (df_mul h.1 k.2) (df_mul h.2 k.1)⟩
theorem dc_eq (h : DC z) (k : DC w) : DP (fun v => z v=w v) :=
  dp_congr (dp_and (h.1.ofPred_eq k.1) (h.2.ofPred_eq k.2)) (fun _ => Complex.ext_iff.symm)
theorem dc_div (h : DC z) (k : DC w) : DC (fun v => z v/w v) := by
  let db := fun v => (w v).re * (w v).re + (w v).im * (w v).im
  have hd : DF db := df_add (df_mul k.1 k.1) (df_mul k.2 k.2)
  have he : ∀ v, db v = Complex.normSq (w v) := fun v => rfl
  constructor
  · have H := df_add (df_div (df_mul h.1 k.1) hd) (df_div (df_mul h.2 k.2) hd)
    simpa only [he,Complex.div_re] using H
  · have H := df_sub (df_div (df_mul h.2 k.1) hd) (df_div (df_mul h.1 k.2) hd)
    simpa only [he,Complex.div_im] using H

theorem dp_log_graph (h : DC z) (k : DC w) : DP (fun v => graph (z v) (w v)) := by
  have hi := df_div k.2 (df_const Real.pi)
  refine dp_or (dp_and (dc_eq h (dc_const 0)) (dc_eq k (dc_const 0))) ?_
  refine dp_and (df_lt (df_const _) k.2) (dp_and (dp_congr (dp_not (df_lt (df_const _) k.2))
    (fun _ => not_lt)) ?_)
  exact dp_and (h.1.ofPred_eq (df_mul (df_un .exp k.1) (df_un .cosR hi)))
    (h.2.ofPred_eq (df_mul (df_un .exp k.1) (df_un .sinR hi)))

theorem dc_log (h : DC z) : DC (fun v => (z v).log) := by
  let A := Option α ⊕ Unit
  let Z := fun v : A→ℝ => z (fun i => v (.inl (some i)))
  have hZ : DC Z := dc_reindex (β := A) h (fun i => Sum.inl (some i))
  let W := fun (x : Bool) (v : A→ℝ) => if x then Complex.mk (v (.inr ())) (v (.inl none))
    else Complex.mk (v (.inl none)) (v (.inr ()))
  have hW (x : Bool) : DC (W x) := by cases x <;> exact ⟨df_input _,df_input _⟩
  have hG (x : Bool) := (dp_log_graph hZ (hW x)).exists_of_finite (α := Option α) (β := Unit)
  constructor
  · apply dp_congr (hG false)
    intro v
    change (∃ w : Unit→ℝ, graph _ _) ↔ _
    simp only [Z,W,Sum.elim_inl,Sum.elim_inr,graph_iff,Bool.false_eq_true,if_false]
    change (∃ w : Unit→ℝ, (z (v∘some)).log = ⟨v none,w ()⟩) ↔ _
    exact ⟨fun ⟨_,e⟩ => congrArg Complex.re e,fun e => ⟨fun _ => _,Complex.ext e rfl⟩⟩
  · apply dp_congr (hG true)
    intro v
    change (∃ w : Unit→ℝ, graph _ _) ↔ _
    simp only [Z,W,Sum.elim_inl,Sum.elim_inr,graph_iff,if_true]
    change (∃ w : Unit→ℝ, (z (v∘some)).log = ⟨w (),v none⟩) ↔ _
    exact ⟨fun ⟨_,e⟩ => congrArg Complex.im e,fun e => ⟨fun _ => _,Complex.ext rfl e⟩⟩

end EAC.ResultI.Count.HP.Local.Real14
end
