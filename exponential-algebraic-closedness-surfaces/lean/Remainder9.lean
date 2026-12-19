module
public import Local9
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Count.HP.Geo
open Local
variable {n p b : ℕ} {s : Fin p ↪ Fin n} {M Z : Set (Space n)} {C : Coeffs n p b}

theorem projection_interior (u : Unary) (h : Def Z) (s : Fin p ↪ Fin n) :
    ∀ᶠ z in residual (Space p), z ∈ base s '' Z → z ∈ interior (base s '' Z) := by
  have h' : Def ((base s '' Z)ᶜ) := Form.neg (proj_form h s)
  filter_upwards [Local.stable (thin_all u p) h'] with z hz he
  rw [closure_compl] at hz
  by_contra hn
  exact hz hn he

/-- At a generic projection value, an isolated branch passing through
a point of Z lies locally in Z. No smoothness of Z is required. -/
theorem generic_core (u : Unary) (hz : Def Z) (hm : Def M)
    (hs : ∀ x ∈ M, SectionAt s M x) :
    ∀ᶠ z in residual (Space p), ∀ x ∈ Z, x ∈ M → base s x = z → x ∈ core Z M := by
  have h : ∀ᶠ z in residual (Space p), ∀ i : ℕ × ℚ,
      z ∈ base s '' ((Z ∩ M) ∩ basic n i) → z ∈ interior (base s '' ((Z ∩ M) ∩ basic n i)) :=
    eventually_countable_forall.mpr fun i => projection_interior u
      (Form.conj (Form.conj hz hm) (basic_def n i)) s
  filter_upwards [h] with z he
  rintro x hx hx' rfl
  obtain ⟨f,_,_,_,hi⟩ := hs x hx'
  obtain ⟨i,hix,hsub⟩ := basic_inside hi
  have hh := he i ⟨x,⟨⟨hx,hx'⟩,hix⟩,rfl⟩
  refine ⟨⟨hx,hx'⟩,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hi,
    mem_nhdsWithin_of_mem_nhds ((cont_base s).continuousAt
      (mem_interior_iff_mem_nhds.mp hh))] with y hy hy' hby
  obtain ⟨v,⟨⟨hv,hmv⟩,hiv⟩,heq⟩ := hby
  have eq : y = v := (hy' hy).symm.trans ((congrArg f heq.symm).trans (hsub hiv hmv))
  exact eq.symm ▸ hv

theorem null_missed {c : Box p b → ℝ} (hc : c ≠ 0) :
    ∀ᶠ z in residual (Space p), z ∉ nullBase c := by
  have h : IsClosed (nullBase c) := by
    unfold nullBase
    rw [ofPred_forall]
    apply isClosed_iInter
    intro y
    apply isClosed_eq _ continuous_const
    exact (show Continuous (jet c 0) from continuous_iff_continuousAt.mpr
      fun _ => (jet_analytic ..).continuousAt).comp (continuous_id.prodMk continuous_const)
  exact residual_of_dense_open h.isOpen_compl (interior_eq_empty_iff_dense_compl.mp (null_empty hc))

abbrev Choice (n p b : ℕ) := (Fin p ↪ Fin n) × (Fin n → Fin b)

def leftOver (Z : Set (Space n)) (C : Coeffs n p b) :=
  {x ∈ Z | ∀ i : Choice n p b, x ∉ core Z (sheet C i.1 i.2)}

/-- Membership in the simultaneous carrier is used for every projected
row. The same leftover works simultaneously for every projection. -/
theorem lower_leftOver (u : Unary) (hb : 0 < b) (hC : ∀ a, C a ≠ 0)
    (hz : Def Z) (hsub : Z ⊆ carrier C) : Lower p (leftOver Z C) := by
  intro s
  have h1 : ∀ᶠ z in residual (Space p), ∀ j, z ∉ nullBase (C (row s j)) :=
    eventually_all.mpr fun j => null_missed (hC _)
  have h2 : ∀ᶠ z in residual (Space p), ∀ r, ∀ x ∈ Z, x ∈ sheet C s r →
      base s x = z → x ∈ core Z (sheet C s r) := by
    apply eventually_all.mpr
    intro r
    have h : Def (sheet C s r) :=
      (sheet_alg C s r).subst_input (by simp) id (fun _ he => .var he)
    exact generic_core u hz h (fun _ h => sheet_section h)
  by_contra hn
  obtain ⟨z,hz,hg,hq⟩ := inside_residual isOpen_interior
    (nonempty_iff_ne_empty.mpr hn) (h1.and h2)
  obtain ⟨x,⟨hx,hl⟩,rfl⟩ := interior_subset hz
  obtain ⟨r,hr⟩ := on_sheet (s := s) hb (hsub hx) (fun j _ => hg j)
  exact hl (s,r) (hq r x hx hr rfl)

end EAC.ResultI.Count.HP.Geo
end
