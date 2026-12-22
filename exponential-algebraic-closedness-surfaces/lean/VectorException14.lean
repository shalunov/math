module
public import VectorMark14
public import TameClocks14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.ManyCapture14
open Geo Capture14 Trace14 SurfaceCount SurfaceSigns
variable {I α : Type} {flag : Bool} {U : Set (α → ℂ)}

def xder (h : Space (p+1) → ℝ) (t : ℝ) (v : Space p) := delta 0 h (Local.put t v)
def values (h : Space (p+1) → ℝ) (t : ℝ) := (fun v => (xder h t v)^2) '' {v | cube v}
def huge (h : (I → ℝ) → Space (p+1) → ℝ) (d : Option I → ℝ) (t : ℝ) (v : Space p) :=
  unit t ∧ cube v ∧ (d none)^2 < (xder (h (d ∘ some)) t v)^2

theorem cube_formula {v : α → Space p} (hv : V flag U v) : Form flag U (fun a => cube (v a)) :=
  Form.all _ fun j => unit_form (hv j)

theorem cube_box {v : Space p} (hv : cube v) : inBox v := fun j =>
  by rw [abs_of_pos (hv j).1];exact (hv j).2.le

theorem plug_der {h : (I → ℝ) → Space (p+1) → ℝ} (hf : SliceGraph flag h)
    {x : α → I → ℝ} {t : α → ℝ} {y : α → Space p}
    (hx : V flag U x) (ht : T flag U t) (hy : V flag U y) (P : α → ℝ → Prop)
    (hp : Form flag (extra U 1) (fun a => P a.1 (Local.readV a.2 0))) :
    Form flag U (fun a => P a (xder (h (x a)) (t a) (y a))) := by
  apply (ex (fun a v => xder (h (x a)) (t a) (y a) = v ∧ P a v)
    (((deltaForm (f:=h) hf 0) (wv hx) (putTerms (w ht) (wv hy)) (fresh flag U)).conj hp)).congr
  intro a;simp

theorem huge_rel {h : (I → ℝ) → Space (p+1) → ℝ} (hf : SliceGraph flag h) :
    VectorRel flag (huge h) := by
  intro α U d t y hd ht hy
  refine (unit_form ht).conj ((cube_formula hy).conj ?_)
  apply plug_der hf (x := fun a => d a ∘ some) (fun i => hd (some i)) ht hy
    (fun a v => d a none ^ 2 < v ^ 2)
  exact lt (sq_term (w (hd none))) (sq_term (fresh flag U))

/-- Only uniformly finitely many horizontal coordinates may have genuinely
unbounded horizontal derivatives across a (possibly open) transverse cube.
This is proved, rather than assuming a fibrewise supremum exists. -/
theorem exceptional [Fintype I] (un : Scalar flag) (Good : (I → ℝ) → Prop)
    {h : (I → ℝ) → Space (p+1) → ℝ} (hf : SliceGraph flag h) (M : ℕ)
    (hb : ∀ x, Good x → ∀ t y, unit t → cube y → |h x (Local.put t y)| ≤ 1)
    (hd : ∀ x, Good x → ∀ z, cube z → DifferentiableAt ℝ (h x) z)
    (hy : ∀ x, Good x → ∀ z, cube z → ∀ j : Fin p, |delta j.succ (h x) z| ≤ M) :
    ∃ K : ℕ, ∀ x, Good x → Size (fun t => unit t ∧ ¬ BddAbove (values (h x) t)) K := by
  classical
  let H (d : Option I → ℝ) := h (d ∘ some)
  have hH : SliceGraph flag H := by
    intro α U d z y hm hz hy'
    exact hf (x := fun a => d a ∘ some) (fun i => hm (some i)) hz hy'
  obtain ⟨_,_,_,K,B,chart⟩ := marked un (fun d => Good (d ∘ some)) (huge_rel hf) (f:=H) hH
    (fun d good t v hp => ⟨abs_le.mpr ⟨by linarith [hp.1.1],hp.1.2.le⟩,cube_box hp.2.1,hb _ good _ _ hp.1 hp.2.1⟩) 1
  refine ⟨K,fun x good S hS => ?_⟩
  obtain ⟨δ,hδ,sep⟩ := separation S
  let C : ℝ := B*(1+p*(M:ℝ))
  have hC : 0 ≤ C := by dsimp [C];positivity
  let L := (2*C+1)/δ
  have hL : 0 < L := by dsimp [L];positivity
  have cutting : C < L*(δ/2) := by dsimp [L];field_simp;linarith
  let d := Uniform.Exact14.field x L
  obtain ⟨D,hD⟩ := chart d good
  have get (t : S) : ∃ i a, unit a ∧ trace (D i) a 0 = t.val ∧
      ∀ s, unit s → huge h d (trace (D i) s 0) (Fin.tail (trace (D i) s)) ∧
          h x (trace (D i) s) = mark (D i) s := by
    obtain ⟨ht,hh⟩ := hS t t.2
    have ex : ∃ y, huge h d t y := by
      by_contra hn
      apply hh
      refine ⟨L^2,?_⟩
      rintro _ ⟨y,yy,rfl⟩
      exact le_of_not_gt (fun e => hn ⟨y,ht,yy,e⟩)
    obtain ⟨i,a,ha,ea,_,HH⟩ := hD t ⟨ht.1.le,ht.2.le⟩ ex
    exact ⟨i,a,ha,ea,HH⟩
  choose i a ha ea hi using get
  have inj : Function.Injective i := by
    intro t u eqi
    by_contra hneq
    let D' := D (i t)
    have bound (s) (hs : unit s) : |speed D' s 0| ≤ δ/2 := by
      obtain ⟨⟨ht,hv,largeval⟩,_⟩ := hi t s hs
      let v := delta 0 (h x) (trace D' s)
      have hg : L^2 < v^2 := by
        change L^2 < (xder (h x) (trace D' s 0) (Fin.tail (trace D' s)))^2 at largeval
        rw [xder,put_tail] at largeval;exact largeval
      have hcub : cube (trace D' s) := by intro j;cases j using Fin.cases with
        | zero => exact ht
        | succ j => exact hv j
      have large' : L < |v| := by nlinarith only [hg,sq_abs v,abs_nonneg v,hL]
      have bd := peak D' (by decide) (h x) hs (hd _ good _ hcub) (fun z hz => (hi t z hz).2) (hy _ good _ hcub)
      rw [abs_mul] at bd
      change |speed D' s 0| * |v| ≤ C at bd
      by_contra! hn
      nlinarith [mul_le_mul_of_nonneg_left large'.le (abs_nonneg (speed D' s 0)),mul_lt_mul_of_pos_right hn hL]
    have der (s : ℝ) (hs : unit s) : HasDerivAt (fun s => trace D' s 0) (speed D' s 0) s :=
      (D'.2 (0 : Fin (p+1)).castSucc).diff 0 (by decide) s ⟨hs.1,hs.2.trans (by norm_num)⟩
    have HH := (convex_Ioo (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun s hs => (der s hs).differentiableAt)
      (fun s hs => (by rw [(der s hs).deriv,Real.norm_eq_abs];exact bound s hs :
        ‖_root_.deriv (fun z => trace D' z 0) s‖ ≤ δ/2)) (ha t) (ha u)
    have et : trace D' (a t) 0 = t.val := ea t
    have eu : trace D' (a u) 0 = u.val := by dsimp [D'];rw [eqi];exact ea u
    rw [et,eu,Real.norm_eq_abs,Real.norm_eq_abs] at HH
    have hab : |a u-a t| ≤ 1 := abs_le.mpr ⟨by linarith [(ha u).1,(ha t).2],by linarith [(ha u).2,(ha t).1]⟩
    have hl := sep u u.2 t t.2 (fun e => hneq (Subtype.ext e.symm))
    linarith [mul_le_mul_of_nonneg_left hab (show 0 ≤ δ/2 by positivity)]
  simpa using Fintype.card_le_of_injective i inj

end EAC.ResultI.Count.HP.Uniform.ManyCapture14
