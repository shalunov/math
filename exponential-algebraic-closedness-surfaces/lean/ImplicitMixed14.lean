module
public import DominantGate14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.SurfaceSigns
open SurfaceCount
variable {I α : Type} {n : ℕ} {b : Bool} {U : Set (α → ℂ)}

def delta (i : Fin n) (f : Space n → ℝ) (z : Space n) :=
  deriv (fun t => f (Function.update z i t)) (z i)

def mixed (f : Space n → ℝ) : List (Fin n) → Space n → ℝ
  | [] => f
  | i::w => delta i (mixed f w)

theorem deltaForm {f : (I → ℝ) → Space n → ℝ} (hf : SliceGraph b f) (i : Fin n) :
    SliceGraph b (fun x => delta i (f x)) := by
  let G := fun (w : I ⊕ Fin n → ℝ) t => f (w ∘ Sum.inl) (Function.update (w ∘ Sum.inr) i t)
  have hG : MapR b G := by
    intro α U w t y hw ht hy
    apply hf (x := fun a => w a ∘ Sum.inl) (fun k => hw (.inl k)) _ hy
    intro k
    by_cases h : k = i
    · subst k; simpa using ht
    simpa [Function.update_of_ne h] using hw (.inr k)
  intro α U x z y hx hz hy
  apply hG.derive (x := fun a => Sum.elim (x a) (z a)) _ (hz i) hy
  rintro (k|j)
  · exact hx k
  exact hz j

theorem mixedForm {f : (I → ℝ) → Space n → ℝ} (hf : SliceGraph b f) (w : List (Fin n)) :
    SliceGraph b (fun x => mixed (f x) w) := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact deltaForm (f := fun x => mixed (f x) w) (b := b) ih i

theorem mixed_germ {f g : Space n → ℝ} {a : Space n} (h : f =ᶠ[𝓝 a] g) (w : List (Fin n)) :
    mixed f w =ᶠ[𝓝 a] mixed g w := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    filter_upwards [ih.eventuallyEq_nhds] with v hv
    have H : Continuous (fun t : ℝ => Function.update v i t) := continuous_const.update _ continuous_id
    have ht : Tendsto (fun t : ℝ => Function.update v i t) (𝓝 (v i)) (𝓝 v) := by
      simpa only [Function.update_eq_self] using (H.continuousAt (x := v i)).tendsto
    exact (hv.comp_tendsto ht).deriv_eq

theorem joined {e : Equiv.Perm (Fin (n+1))} {z : α → Space n} {t : α → ℝ}
    (hz : V b U z) (ht : T b U t) : V b U (fun a => putL e (z a,t a)) := by
  intro k
  obtain ⟨i,rfl⟩ := e.surjective k
  simp only [putL_coord]
  exact putTerms ht hz i

theorem distances {p q y : α → ℝ} (hp : T b U p) (hq : T b U q) (hy : T b U y) :
    Form b U (fun a => dist (p a) (y a) < dist (q a) (y a)) := by
  let a := sub hp hy
  let d := sub hq hy
  have h₁ : T b U (fun z => (p z-y z)*(p z-y z)) := by
    simpa only [T,Complex.ofReal_mul] using a.mul a
  have h₂ : T b U (fun z => (q z-y z)*(q z-y z)) := by
    simpa only [T,Complex.ofReal_mul] using d.mul d
  exact (lt h₁ h₂).congr fun x => by rw [Real.dist_eq,Real.dist_eq,←sq,←sq,sq_lt_sq]

def packet (w : Option I ⊕ Fin n → ℝ) := w ∘ Sum.inl
def xy (w : Option I ⊕ Fin n → ℝ) := w ∘ Sum.inr

def root (q : Equation I n) (e : Equiv.Perm (Fin (n+1))) (w : Option I ⊕ Fin n → ℝ) (t : ℝ) :=
  val q (packet w ∘ some,putL e (xy w,t)) = 0

theorem rootForm (q : Equation I n) (e : Equiv.Perm (Fin (n+1))) :
    Test false (root q e) := by
  intro α U w t hw ht
  exact eq (valExpr q (x := fun a => packet (w a) ∘ some) (fun i => hw (.inl (some i)))
    (joined (e := e) (z := fun a => xy (w a)) (fun i => hw (.inr i)) ht)) (c 0)

def closer (q : Equation I n) (e : Equiv.Perm (Fin (n+1))) (w : Option I ⊕ Fin n → ℝ) (_ t : ℝ) :=
  root q e w t ∧ ∀ y, root q e w y → y ≠ t → dist t (packet w none) < dist y (packet w none)

theorem closerForm (q : Equation I n) (e : Equiv.Perm (Fin (n+1))) : Rel false (closer q e) := by
  intro α U w s t hw hs ht
  refine (rootForm q e hw ht).conj ?_
  apply allR
  exact imp (rootForm q e (wv hw) (fresh false _)) (imp (eq (fresh false _) (Uniform.w ht)).neg
    (distances (Uniform.w ht) (fresh false _) (Uniform.w (hw (.inl none)))))

def anchored (q : Equation I n) (e : Equiv.Perm (Fin (n+1))) (p : Option I → ℝ) (z : Space n) :=
  first (closer q e) (Sum.elim p z) 0

theorem anchorForm (q : Equation I n) (e : Equiv.Perm (Fin (n+1))) : SliceGraph false (anchored q e) := by
  intro α U p z y hp hz hy
  apply first_form (R := closer q e) (closerForm q e) (x := fun a => Sum.elim (p a) (z a)) _ (c 0) hy
  rintro (k|j)
  · exact hp k
  exact hz j

/-- The uniform, total, semialgebraic selector equals the true local implicit branch
as a germ, not merely at the center. Other roots arbitrarily nearby in *other*
fibers do not invalidate this statement. -/
theorem anchor_germ (q : Equation I n) (e : Equiv.Perm (Fin (n+1))) (x : I → ℝ)
    (a : Space n) (t : ℝ) (g : Space n → ℝ) (hc : ContinuousAt g a) (he : g a = t)
    (hs : ∀ᶠ v in 𝓝 a, val q (x,putL e (v,g v)) = 0)
    (hu : ∀ᶠ w in 𝓝 (a,t), val q (x,putL e w) = 0 → g w.1 = w.2) :
    anchored q e (fun i => i.elim t x) =ᶠ[𝓝 a] g := by
  obtain ⟨ε,hε,H⟩ := Metric.eventually_nhds_iff.mp hu
  have near : ∀ᶠ v in 𝓝 a, dist (g v) t < ε := by
    rw [← he]
    exact hc.eventually (Metric.ball_mem_nhds _ hε)
  filter_upwards [hs,near,Metric.ball_mem_nhds a hε] with v hv hgt hva
  let w := Sum.elim (fun i => Option.elim i t x) v
  have unique (y : ℝ) (hy : root q e w y) (hclose : dist y t ≤ dist (g v) t) : g v = y :=
    H (show dist (v,y) (a,t) < ε by rw [Prod.dist_eq];exact max_lt hva (hclose.trans_lt hgt)) hy
  have hg : closer q e w 0 (g v) := ⟨hv,fun y hy hne =>
    lt_of_not_ge fun h => hne (unique y hy h).symm⟩
  apply first_least (R := closer q e) (x := w) (t := 0)
  refine ⟨hg,fun y hy => ?_⟩
  by_cases hh : g v = y
  · exact hh.le
  exact (lt_asymm (hg.2 y hy.1 (Ne.symm hh)) (hy.2 (g v) hg.1 hh)).elim

end EAC.ResultI.Count.HP.Uniform.SurfaceSigns
end
