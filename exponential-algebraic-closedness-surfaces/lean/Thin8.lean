module
public import Boxes8
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI.Count.HP.Local
variable {n : ℕ} {P : Space n → ℝ → Prop} {S : Set (Space n)}

theorem rat_inside {a b : ℝ} (h : a < b) :
    ∃ c d : ℚ, (c:ℝ) < d ∧ Ioo (c:ℝ) d ⊆ Ioo a b := by
  obtain ⟨c,hc,he⟩ := exists_rat_btwn h
  obtain ⟨d,hd,hf⟩ := exists_rat_btwn he
  exact ⟨c,d,hd,Ioo_subset_Ioo hc.le hf.le⟩

theorem hit_interval (hp : Binary P) (a b : ℝ) :
    Def {x | ∃ t ∈ Ioo a b, P x t} := by
  apply exR (fun x t => t ∈ Ioo a b ∧ P x t)
  have t := read_tuple (vars n) 1 0
  exact ((lt (lit a) t).conj (lt t (lit b))).conj (hp (wv (identity n) 1) t)

theorem contains_interval (hp : Binary P) (a b : ℝ) :
    Def {x | ∀ t ∈ Ioo a b, P x t} := by
  apply allR (fun x t => t ∈ Ioo a b → P x t)
  have t := read_tuple (vars n) 1 0
  exact impl ((lt (lit a) t).conj (lt t (lit b))) (hp (wv (identity n) 1) t)

theorem generic_finite (u : Unary) (h : Thin n) (hp : Binary P)
    (he : interior (sectionSet P) = ∅) :
    ∀ᶠ x in residual (Space n), {t | P x t}.Finite := by
  have hc : ∀ᶠ x in residual (Space n), ∀ a b : ℚ, (a:ℝ) < b →
      ¬ ∀ t ∈ Ioo (a:ℝ) b, P x t := by
    refine eventually_countable_forall.mpr fun a => eventually_countable_forall.mpr fun b => ?_
    by_cases hab : (a:ℝ) < b
    · filter_upwards [misses h (contains_interval hp a b) (empty_rectangle he hab)] with x hx
      exact fun _ ht => hx (subset_closure ht)
    exact Eventually.of_forall fun _ hh => (hab hh).elim
  filter_upwards [hc] with x hx
  apply fiber_finite u hp x
  by_contra hn
  obtain ⟨a,b,hab,hs⟩ := isOpen_interior.exists_Ioo_subset (nonempty_iff_ne_empty.mpr hn)
  obtain ⟨c,d,hcd,he'⟩ := rat_inside hab
  exact hx c d hcd fun _ ht => interior_subset (hs (he' ht))

theorem inside_residual {T : Set (Space n)} (ho : IsOpen T) (ht : T.Nonempty)
    {Q : Space n → Prop} (h : ∀ᶠ x in residual (Space n), Q x) :
    ∃ x ∈ T, Q x := by
  have hd : Dense {x | Q x} := dense_of_mem_residual h
  exact hd.inter_open_nonempty T ho ht

/-- A dense box would yield, on a common residual set of base points,
finite fibers meeting every rational subinterval of a fixed open interval. -/
theorem thin_step (u : Unary) (h : Thin n) : Thin (n+1) := by
  intro X hX he
  let P : Space n → ℝ → Prop := fun x t => put t x ∈ X
  have hp : Binary P := binary_put hX
  have hh : sectionSet P = X := by
    ext z
    change put (z 0) (Fin.tail z) ∈ X ↔ _
    rw [put,Fin.cons_self_tail]
  have hfin := generic_finite u h hp (hh.symm ▸ he)
  have hst : ∀ᶠ x in residual (Space n), ∀ a b : ℚ,
      x ∈ closure {y | ∃ t ∈ Ioo (a:ℝ) b, P y t} → ∃ t ∈ Ioo (a:ℝ) b, P x t :=
    eventually_countable_forall.mpr fun a =>
      eventually_countable_forall.mpr fun b => stable h (hit_interval hp a b)
  by_contra hn
  have hne : ((join n) ⁻¹' interior (closure X)).Nonempty :=
    (nonempty_iff_ne_empty.mpr hn).preimage (join n).surjective
  obtain ⟨⟨t,y⟩,hy⟩ := hne
  have ho : IsOpen ((join n) ⁻¹' interior (closure X)) := isOpen_interior.preimage (join n).continuous
  obtain ⟨I,hi,V,hv,hsub⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds hy)
  obtain ⟨x,hx,hf,hs⟩ := inside_residual isOpen_interior
    (show (interior V).Nonempty from ⟨y,mem_interior_iff_mem_nhds.mpr hv⟩) (hfin.and hst)
  let B := {s | P x s}
  obtain ⟨a,b,hab,hi'⟩ := isOpen_interior.exists_Ioo_subset
    (show (interior I).Nonempty from ⟨t,mem_interior_iff_mem_nhds.mpr hi⟩)
  have hw : (Ioo a b ∩ Bᶜ).Nonempty := by
    by_contra h'
    exact (Ioo_infinite hab) (hf.subset (by
      intro s hss
      by_contra hns
      exact h' ⟨s,hss,hns⟩))
  obtain ⟨c,d,hcd,ht⟩ := (isOpen_Ioo.inter hf.isClosed.isOpen_compl).exists_Ioo_subset hw
  obtain ⟨l,r,hlr,hl⟩ := rat_inside hcd
  have e : x ∈ closure {y | ∃ s ∈ Ioo (l:ℝ) r, P y s} := by
    obtain ⟨s,hm⟩ := nonempty_Ioo.mpr hlr
    have hp' : (s,x) ∈ closure ((join n) ⁻¹' X) := by
      rw [← Homeomorph.preimage_closure]
      exact interior_subset (s := closure X) (hsub (show (s,x) ∈ I ×ˢ V from
        ⟨interior_subset (hi' (ht (hl hm)).1),interior_subset hx⟩))
    apply _root_.mem_closure_iff.mpr
    intro U hu hxu
    obtain ⟨⟨s',x'⟩,⟨hs',hx'⟩,he'⟩ := _root_.mem_closure_iff.mp hp' _ (isOpen_Ioo.prod hu) ⟨hm,hxu⟩
    exact ⟨x',hx',s',hs',he'⟩
  obtain ⟨s,hs',hp'⟩ := hs l r e
  exact (ht (hl hs')).2 hp'

theorem thin_all (u : Unary) (n : ℕ) : Thin n := by
  induction n with
  | zero =>
    intro X _ he
    have h : X = ∅ := by
      by_contra hn
      obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hn
      have hh := eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hx
      rw [hh,interior_univ] at he
      exact univ_nonempty.ne_empty he
    simp [h]
  | succ n ih => exact thin_step u ih

end EAC.ResultI.Count.HP.Local
end
