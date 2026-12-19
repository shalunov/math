module
public import Thin8
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI.Count.HP.Local

variable {n p : ℕ} {S : Set (Space n)}

def slice (S : Set (Space n)) (s : Fin p → Fin n) (z : Space p) :=
  {x ∈ S | x ∘ s = z}

def scalar (S : Set (Space n)) (s : Fin p → Fin n) (j : Fin n) (z : Space p) (t : ℝ) :=
  ∃ x ∈ S, x ∘ s = z ∧ x j = t

theorem scalar_form (h : Def S) (s : Fin p → Fin n) (j : Fin n) :
    Binary (scalar S s j) := by
  intro α U z t hz ht
  apply exV (fun a x => x ∈ S ∧ x ∘ s = z a ∧ x j = t a)
  have hy := read_tuple U n
  exact (at_tuple h hy).conj ((same (proj hy s) (wv hz n)).conj (eq (hy j) (wc ht n)))

theorem projected_finite (u : Unary) (h : Def S) (hd : DimLE p S) (s : Fin p ↪ Fin n) :
    ∀ᶠ z in residual (Space p), (slice S s z).Finite := by
  have hh (j : Fin n) :
      ∀ᶠ z in residual (Space p), {t | scalar S s j z t}.Finite := by
    by_cases hj : j ∈ range s
    · obtain ⟨i,rfl⟩ := hj
      apply Eventually.of_forall
      intro z
      apply (finite_singleton (z i)).subset
      rintro _ ⟨x,_,e,rfl⟩
      exact congrFun e i
    let v : Fin (p+1) ↪ Fin n := ⟨Fin.cons j s,Fin.cons_injective_iff.mpr ⟨hj,s.injective⟩⟩
    apply generic_finite u (thin_all u p) (scalar_form h s j)
    have sub : sectionSet (scalar S s j) ⊆ (fun x : Space n => x ∘ v) '' S := by
      rintro y ⟨x,hx,he,hj'⟩
      refine ⟨x,hx,?_⟩
      funext a
      cases a using Fin.cases with
      | zero => simpa only [Function.comp_apply,v,Function.Embedding.coeFn_mk,Fin.cons_zero] using hj'
      | succ i => simpa only [Function.comp_apply,v,Function.Embedding.coeFn_mk,Fin.cons_succ] using congrFun he i
    exact subset_empty_iff.mp ((interior_mono sub).trans (hd v).le)
  filter_upwards [eventually_countable_forall.mpr hh] with z hz
  apply (Set.Finite.pi' (t := fun j => {t | scalar S s j z t}) hz).subset
  exact fun x hx j => ⟨x,hx.1,hx.2,rfl⟩

theorem proj_form (h : Def S) (s : Fin p → Fin n) :
    Def ((fun x : Space n => x ∘ s) '' S) := by
  apply exV (fun z x => x ∈ S ∧ x ∘ s = z)
  exact (at_tuple h (read_tuple _ n)).conj (same (proj (read_tuple _ n) s) (wv (identity p) n))

/-- A countable basis of boxes with formula descriptions. -/
def basic (n : ℕ) (i : ℕ × ℚ) := ball (TopologicalSpace.denseSeq (Space n) i.1) (i.2:ℝ)

theorem basic_def (n : ℕ) (i : ℕ × ℚ) : Def (basic n i) := by
  by_cases hi : 0 < (i.2:ℝ)
  · apply (box_form (identity n) (fixed (x := TopologicalSpace.denseSeq (Space n) i.1))
      (lit (i.2:ℝ))).congr
    exact fun _ => box_iff hi
  apply (lt (U := vars n) (lit 0) (lit 0)).congr
  exact fun x => iff_of_false (lt_irrefl _) fun hx => hi (dist_nonneg.trans_lt hx)

theorem basic_inside {T : Set (Space n)} {x : Space n} (h : T ∈ 𝓝 x) :
    ∃ i, x ∈ basic n i ∧ basic n i ⊆ T := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨a,ha⟩ := (TopologicalSpace.denseRange_denseSeq (Space n)).exists_dist_lt x (half_pos hr)
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn ha
  refine ⟨(a,b),hb,fun y hy => hsub ?_⟩
  rw [mem_ball,dist_comm]
  exact (dist_triangle x (TopologicalSpace.denseSeq (Space n) a) y).trans_lt (by
    have hz : dist (TopologicalSpace.denseSeq (Space n) a) y < (b:ℝ) := by
      rw [dist_comm]
      exact
        (show dist y (TopologicalSpace.denseSeq (Space n) a) < (b:ℝ) from hy)
    linarith)

end EAC.ResultI.Count.HP.Local
end
