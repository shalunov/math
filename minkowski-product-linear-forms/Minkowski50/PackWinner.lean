module

public import Minkowski50.PackCuts
public import Minkowski50.Torus

@[expose] public section

open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Frame
open scoped Classical
variable {n r s t : ℕ}
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
set_option linter.unusedSectionVars false

open Real

variable {A : Mat n}

lemma cut_exists (hn : 0 < n) (ha : A.det ≠ 0) (x : Euc n)
    (p : Pack n) (hp : gram (dil A x) p < 1) : ∃ v : Mark A, x ∈ cut v := by
  let B := dil A x
  have hd : B.det ≠ 0 := by unfold B; rw [dil_det hn]; exact ha
  have hs : log (gram B p) < 0 := (log_neg_iff (gram_pos hd p)).mpr hp
  obtain ⟨F,hF⟩ := local_marks ha x
  let slope : Mark A × Mark A → ℝ := fun z =>
    (log (gram B (rep z.2)) - log (gram B (rep z.1))) /
    ((rep z.1).k - ((rep z.2).k:ℝ))
  have hr : 0 < -log (gram B p) / ((p.k:ℝ)+1) :=
    div_pos (neg_pos.mpr hs) (by positivity)
  obtain ⟨a,⟨ha',ha''⟩,havo⟩ := (Set.Ioo_infinite hr).exists_notMem_finset
    ((F ×ˢ F).image slope)
  have hp' : score B p a < 0 := by
    have hh := (lt_div_iff₀ (by positivity : (0:ℝ) < (p.k:ℝ)+1)).mp ha''
    unfold score
    linarith only [ha',hh]
  have hmark : ∀ q : Pack n, score B q a < 0 → mark A q ∈ F := by
    intro q hq
    apply hF.self_of_nhds
    apply score_small ha'.le
    rw [score_rep]
    exact hq
  obtain ⟨v,hv,hm⟩ := Finset.exists_min_image F (fun w => score B (rep w) a)
    ⟨_,hmark p hp'⟩
  have hv' : score B (rep v) a < 0 :=
    ((hm _ (hmark p hp')).trans_eq (score_rep p x a)).trans_lt hp'
  have ht : ∀ q : Pack n, score B (rep v) a = score B q a → (rep v).k = q.k := by
    intro q hq
    by_contra hne
    have hkr : (rep (mark A q)).k = q.k := congrArg Sigma.fst (key_rep (mark A q))
    have hvq : (rep v).k ≠ (rep (mark A q)).k := by rw [hkr]; exact hne
    have hneq : ((rep v).k:ℝ) - (rep (mark A q)).k ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast hvq)
    apply havo
    refine Finset.mem_image.mpr ⟨(v,mark A q),
      Finset.mem_product.mpr ⟨hv,hmark q (hq ▸ hv')⟩,?_⟩
    have he : score B (rep v) a = score B (rep (mark A q)) a :=
      hq.trans (score_rep q x a).symm
    unfold score at he
    apply (div_eq_iff hneq).mpr
    linarith only [he]
  have hmin : Short B (rep v) a := by
    intro q
    have hle : score B (rep v) a ≤ score B q a := by
      rcases lt_or_ge (score B q a) 0 with hq|hq
      · exact (hm _ (hmark q hq)).trans_eq (score_rep q x a)
      · exact hv'.le.trans hq
    exact ⟨hle,fun hne => hle.lt_of_ne (fun h => hne (ht _ h))⟩
  refine ⟨v,a,ha',hv',fun w hw => (hmin (rep w)).1.lt_of_ne (fun he => hw ?_)⟩
  apply Subtype.ext
  have hkey : key A (rep v) = key A (rep w) := short_tie hd hmin he.symm
  simpa using hkey.symm

theorem stable_of_no_cut (hn : 0 < n) (ha : |A.det| = 1) (x : Euc n)
    (h : ∀ v : Mark A, x ∉ cut v) : Stable (dil A x) := by
  have hd : A.det ≠ 0 := by intro h0; simp [h0] at ha
  refine ⟨by rw [dil_det hn,ha],fun k _ _ U hU hne => ?_⟩
  have hf : Full U := Full.right (X:=dil A x) ((full_pos _).mpr
    ((vol_nn _).lt_of_ne (Ne.symm hne)))
  by_contra! hm
  obtain ⟨v,hv⟩ := cut_exists hn hd x ⟨k,U,hU,hf⟩ hm
  exact h v hv

end Inhomogeneous.Frame
end
