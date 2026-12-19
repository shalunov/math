module
public import Fill
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

namespace Branch
open Polynomial

open Complex
variable {r : ℝ} {P : Eqn}

def sheetRel (P : Eqn) (r : ℝ) : Setoid {f // Sheet P r f} where
  r f g := ∃ k : ℤ, ∀ v, f.val (v + k * τ) = g.val v
  iseqv := {
    refl := fun _ => ⟨0,by simp⟩
    symm := by
      rintro f g ⟨k,h⟩
      refine ⟨-k,fun v => ?_⟩
      rw [← h,show v + (↑(-k):ℂ) * τ + k * τ = v by push_cast;ring]
    trans := by
      rintro f g l ⟨k,h⟩ ⟨j,h'⟩
      refine ⟨j+k,fun v => ?_⟩
      rw [← h',← h,Int.cast_add,add_mul,add_assoc]
  }

abbrev Ends (P : Eqn) (r : ℝ) := Quotient (sheetRel P r)
def representative (i : Ends P r) := i.out.val
theorem rep_sheet (i : Ends P r) : Sheet P r (representative i) := i.out.property

theorem H_nonempty (hr : 0 < r) : (H r).Nonempty := by
  have he : ∃ z : ℂ, z ∈ ball (0:ℂ) r ∧ z ≠ 0 :=
    ((eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hr))).and
      (eventually_mem_nhdsWithin (a := (0:ℂ)) (s := {0}ᶜ))).exists
  obtain ⟨z,hz,h⟩ := he
  exact ⟨log z,by rwa [H,mem_preimage,exp_log h]⟩

theorem ends_finite (hm : P.Monic) (hr : 0 < r) (reg : ∀ z ∈ disk r, Regular P z) :
    Finite (Ends P r) := by
  obtain ⟨v,hv⟩ := H_nonempty hr
  have : Finite {f // Sheet P r f} := (finite_sheets hm hr reg hv).to_subtype
  infer_instance

theorem rep_period (hm : P.Monic) (hr : 0 < r) (reg : ∀ z ∈ disk r, Regular P z)
    (i : Ends P r) : ∃ e, Primitive (representative i) e := by
  obtain ⟨v,hv⟩ := H_nonempty hr
  exact (rep_sheet i).period hm hr reg hv

theorem rep_det (hr : 0 < r) (reg : ∀ z ∈ disk r, Regular P z)
    {i j : Ends P r} {u v : ℂ} (hv : v ∈ H r) (he : exp u = exp v)
    (hh : representative i u = representative j v) : i = j := by
  obtain ⟨k,hk⟩ := exp_eq_exp_iff_exists_int.mp he
  have eq := ((rep_sheet i).shift k).det (rep_sheet j) hr reg hv (by rw [hk] at hh; exact hh)
  have hrel : (sheetRel P r).r i.out j.out := ⟨k,fun v => congrFun eq v⟩
  exact i.out_eq.symm.trans ((Quotient.sound hrel).trans j.out_eq)

theorem rep_disjoint (hr : 0 < r) (reg : ∀ z ∈ disk r, Regular P z)
    {i j : Ends P r} {x y : ℂ} {e d : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : y ∈ inside d r) (he : x^e = y^d)
    (hh : fill (representative i) e x = fill (representative j) d y) : i = j := by
  rw [fill_off _ _ hx,fill_off _ _ hy] at hh
  apply rep_det hr reg (u := e * log x) (v := d * log y) _ _ hh
  · rw [H,mem_preimage,exp_nat_mul,exp_log hy]
    exact h
  · rw [exp_nat_mul,exp_log hx,exp_nat_mul,exp_log hy,he]

def CompleteLifts (P : Eqn) (r : ℝ) := ∀ v ∈ H r, ∀ w, val P (exp v) w = 0 →
  ∃ f, Sheet P r f ∧ f v = w

theorem rep_cover (lifted : CompleteLifts P r) (e : Ends P r → ℕ)
    (per : ∀ i, Primitive (representative i) (e i)) {z w : ℂ}
    (hz : z ∈ disk r) (hw : val P z w = 0) :
    ∃ i, ∃ x : ℂ, x ^ e i = z ∧ fill (representative i) (e i) x = w := by
  have h0 : z ≠ 0 := hz.2
  have hv : log z ∈ H r := by rw [H,mem_preimage,exp_log h0]; exact hz.1
  obtain ⟨f,s,hf⟩ := lifted (log z) hv w (by rwa [exp_log h0])
  let i : Ends P r := Quotient.mk _ ⟨f,s⟩
  have hrel : (sheetRel P r).r i.out ⟨f,s⟩ := Quotient.exact (Quotient.out_eq i)
  obtain ⟨k,hk⟩ := hrel
  let v := log z + k * τ
  let u := v / (e i:ℂ)
  have hu : (e i:ℂ) * u = v := mul_div_cancel₀ v (by exact_mod_cast (per i).1.ne')
  refine ⟨i,exp u,?_,?_⟩
  · rw [← exp_nat_mul,hu,show exp v = exp (log z) from exp_periodic.int_mul k _,exp_log h0]
  · rw [fill_off _ _ (exp_ne_zero u),(per i).descend_exp,hu]
    exact (hk (log z)).trans hf


/-- Finite normalization above a disk. Each chart is unramified off its center,
and distinct charts never give the same point off the exceptional fiber. -/
structure Atlas (P : Eqn) (r : ℝ) where
  Index : Type
  fin : Finite Index
  e : Index → ℕ
  g : Index → ℂ → ℂ
  charts : ∀ i, Chart P r (e i) (g i)
  disjoint : ∀ i j x y, x ≠ 0 → y ≠ 0 → y ∈ inside (e j) r →
    x ^ e i = y ^ e j → g i x = g j y → i = j
  cover : ∀ z ∈ disk r, ∀ w, val P z w = 0 → ∃ i, ∃ x : ℂ, x ^ e i = z ∧ g i x = w

theorem build_atlas (hm : P.Monic) (hr : 0 < r) (reg : ∀ z ∈ disk r, Regular P z)
    (lifted : CompleteLifts P r) : Nonempty (Atlas P r) := by
  choose e per using rep_period hm hr reg
  exact ⟨⟨Ends P r,ends_finite hm hr reg,e,fun i => fill (representative i) (e i),
    fun i => (rep_sheet i).chart hm hr reg (per i),
    fun _ _ _ _ hx hy h he hh => rep_disjoint hr reg hx hy h he hh,
    fun _ hz _ hw => rep_cover lifted e per hz hw⟩⟩

/-- Even the special fiber is covered. A root absent from the chart centers
would have a neighborhood missed by every sheet, contradicting continuity of roots. -/
theorem Atlas.special (A : Atlas P r) (hm : P.Monic) (hr : 0 < r) {b : ℂ}
    (hb : val P 0 b = 0) : ∃ i, A.g i 0 = b := by
  have : Finite A.Index := A.fin
  by_contra! hn
  have avoid : ∀ᶠ q : ℂ × ℂ in 𝓝 (0,b), ∀ i : A.Index, ∀ x : ℂ,
      x ^ A.e i = q.1 → A.g i x ≠ q.2 := by
    apply eventually_all.mpr
    intro i
    have hc := ((A.charts i).analytic 0 (mem_of_mem_nhds
      (around (A.charts i).pos hr))).continuousAt
    have ht : ContinuousAt (fun u : ℂ × ℂ => A.g i u.1 - u.2) (0,b) :=
      (hc.comp (f := Prod.fst) (x := ((0:ℂ),b)) continuousAt_fst).sub continuousAt_snd
    obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (ht.eventually_ne (sub_ne_zero.mpr (hn i)))
    filter_upwards [prod_mem_nhds (ball_mem_nhds (0:ℂ) (pow_pos hδ (A.e i)))
      (ball_mem_nhds b hδ)] with q hq x hx
    have hx' : ‖x‖ < δ := by
      by_contra! he
      have hpow : ‖q.1‖ < δ ^ A.e i := mem_ball_zero_iff.mp hq.1
      rw [← hx, norm_pow] at hpow
      exact hpow.not_ge (pow_le_pow_left₀ hδ.le he _)
    exact sub_ne_zero.mp (hsub (show (x,q.2) ∈ ball (0,b) δ by
      change max (dist x 0) (dist q.2 b) < δ
      exact max_lt (by simpa using hx') hq.2))
  obtain ⟨ε,hε,ha⟩ := Metric.mem_nhds_iff.mp avoid
  have near := root_near hm hb hε
  obtain ⟨z,⟨hz,hz'⟩,hz0⟩ := ((near.and (eventually_mem_set.mpr (ball_mem_nhds 0 hε))).filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ)) |>.and (eventually_mem_set.mpr
      (show disk r ∈ 𝓝[≠] 0 from inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) hr)) self_mem_nhdsWithin))).exists
  obtain ⟨w,hw,hw'⟩ := hz
  obtain ⟨i,x,hx,he⟩ := A.cover z hz0 w hw
  exact ha (show (z,w) ∈ ball (0,b) ε by
    change max (dist z 0) (dist w b) < ε
    exact max_lt hz' hw') i x hx he

theorem Atlas.all (A : Atlas P r) (hm : P.Monic) (hr : 0 < r) {z w : ℂ}
    (hz : z ∈ ball 0 r) (hw : val P z w = 0) :
    ∃ i, ∃ x : ℂ, x ^ A.e i = z ∧ A.g i x = w := by
  by_cases h : z = 0
  · subst z
    obtain ⟨i,hi⟩ := A.special hm hr hw
    exact ⟨i,0,zero_pow (A.charts i).pos.ne',hi⟩
  · exact A.cover _ ⟨hz,h⟩ _ hw

end Branch
end EAC.ResultI
end
