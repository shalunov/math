module
public import Special10
@[expose] public section
noncomputable section
open Set Cardinal
namespace EAC.ResultI.Count.HP.Path
variable {a : ℝ} [Tame] {n d : ℕ}

/-- Algebraic closure inside the actual field, viewed as a complex algebra. -/
def hull (S : Set (H a)) :=
  (Subalgebra.algebraicClosure (Algebra.adjoin ℂ S) (H a)).restrictScalars ℂ

theorem hull_eq (S : Set (H a)) : (↑(hull S) : Set (H a)) = (geom (H a)).closure S :=
  AlgebraicIndependent.matroid_closure_eq.symm

theorem hull_sub (S : Set (H a)) : S ⊆ hull S := by
  rw [hull_eq]
  exact (geom (H a)).subset_closure S (by simp [geom])

theorem hull_linear (S : Set (H a)) {x : Fin n → H a} (h : range x ⊆ hull S) (b : Row n) :
    linear b x ∈ hull S :=
  (hull S).sum_mem fun j _ => (hull S).mul_mem ((hull S).intCast_mem _) (h (mem_range_self j))

theorem hull_const (S : Set (H a)) {x : H a} (h : ordinary a x = 0) : x ∈ hull S := by
  obtain ⟨_,rfl⟩ := (constants_exact _).mp h
  exact (hull S).algebraMap_mem _

theorem transc {x : H a} (h : ordinary a x ≠ 0) : Transcendental ℂ x := by
  intro hx
  let K := AlgebraicClosure (H a)
  have hm : algebraMap (H a) K x ∈ algebraicClosure ℂ K :=
    mem_algebraicClosure_iff.mpr (hx.algHom (IsScalarTower.toAlgHom ℂ (H a) K))
  rw [(IsAlgClosed.algebraicClosure_eq_bot_iff ℂ K).mpr inferInstance] at hm
  obtain ⟨c,hc⟩ := IntermediateField.mem_bot.mp hm
  apply h
  apply (constants_exact _).mpr
  exact ⟨c,(algebraMap (H a) K).injective (by rw [← IsScalarTower.algebraMap_apply, hc])⟩

theorem line_spans {S : Set (H a)} (hr : (geom (H a)).cRk S ≤ 1)
    {z : H a} (hz : z ∈ hull S) (ht : ordinary a z ≠ 0) : S ⊆ hull {z} := by
  let M := geom (H a)
  have hi : AlgebraicIndependent ℂ (fun _ : Unit => z) :=
    algebraicIndependent_unique_type_iff.mpr (transc ht)
  have hI : M.Indep {z} := by simpa only [range_const] using
    (show M.Indep (range (fun _ : Unit => z)) from hi.to_subtype_range)
  rw [hull_eq]
  rw [← SetLike.mem_coe,hull_eq] at hz
  intro x hx
  by_contra he
  obtain ⟨hI',hne⟩ := (hI.notMem_closure_iff (e := x) (by simp [M,geom])).mp he
  have hle := hI'.cardinalMk_le_cRk_of_subset
    (show insert x {z} ⊆ M.closure S from insert_subset (hull_sub S hx |> fun h => hull_eq S ▸ h)
      (singleton_subset_iff.mpr hz))
  rw [M.cRk_closure] at hle
  have : # (insert x {z} : Set (H a)) ≤ 1 := hle.trans hr
  rw [mk_insert hne,mk_singleton] at this
  norm_num at this

theorem ax_bound {w y : Fin d → H a} {S : Set (H a)} (ax : AxAt a)
    (hy : ∀ i, y i ≠ 0) (hd : ∀ i, ordinary a (y i) = y i * ordinary a (w i))
    (hi : Independent w) (hn : ∃ i, ordinary a (w i) ≠ 0)
    (hw : range w ⊆ hull S) (hz : range y ⊆ hull S) :
    (d : Cardinal) + 1 ≤ (geom (H a)).cRk S := by
  obtain ⟨t,ht⟩ := ax d w y hy hd hi hn
  have h : (geom (H a)).Indep (range (fun i => Sum.elim w y (t i))) := ht.to_subtype_range
  have hs : range (fun i => Sum.elim w y (t i)) ⊆ (geom (H a)).closure S := by
    rw [← hull_eq]
    rintro _ ⟨i,rfl⟩
    change Sum.elim w y (t i) ∈ hull S
    cases t i with
    | inl j => exact hw (mem_range_self j)
    | inr j => exact hz (mem_range_self j)
  have he := h.cardinalMk_le_cRk_of_subset hs
  rw [Matroid.cRk_closure,mk_range_eq _ ht.injective,mk_fin,Nat.cast_add,Nat.cast_one] at he
  exact he

/-- Finite rank saturation, keeping the exact ground family. -/
theorem full_tuple {ι : Type} [Finite ι] {z : ι → H a}
    (h : #ι ≤ (geom (H a)).cRk (range z)) : AlgebraicIndependent ℂ z := by
  classical
  obtain ⟨B,hB⟩ := (geom (H a)).exists_isBasis (range z) (by simp [geom])
  rw [← hB.cardinalMk_eq_cRk] at h
  obtain ⟨u⟩ := (le_def _ _).mp h
  choose s hs using fun i => (show ∃ j, z j = (u i).val from hB.subset (u i).property)
  have hinj : Function.Injective s := fun i j e =>
    u.injective (Subtype.ext ((hs i).symm.trans (by rw [e,hs])))
  choose v hv using Finite.surjective_of_injective hinj
  have hI : AlgebraicIndependent ℂ ((↑) : B → H a) := hB.indep
  have he : z = fun i => (u (v i)).val := by funext i; exact (congrArg z (hv i)).symm.trans (hs _)
  rw [he]
  exact hI.comp (u ∘ v) (u.injective.comp (Function.RightInverse.injective hv))

omit [Tame] in
theorem extend_base {K : Type} [Field K] [Algebra ℂ K] {z : K} {y : Fin d → K}
    (ha : AlgebraicIndependent ℂ (Sum.elim y (fun _ : Unit => z))) :
    AlgebraicIndependent (Subalgebra.algebraicClosure (Algebra.adjoin ℂ {z}) K) y := by
  let R := Algebra.adjoin ℂ (range (fun _ : Unit => z))
  have hi : AlgebraicIndependent R y := (AlgebraicIndependent.sumElim_iff.mp ha).2
  have h : AlgebraicIndependent (Subalgebra.algebraicClosure R K) y := hi.extendScalars _
  have he : R = Algebra.adjoin ℂ {z} := by unfold R; rw [range_const]
  rwa [he] at h

theorem free_power {w y : Fin d → H a} {z : H a} (ax : AxAt a)
    (hy : ∀ i, y i ≠ 0) (hd : ∀ i, ordinary a (y i) = y i * ordinary a (w i))
    (hi : Independent w) (hn : ∃ i, ordinary a (w i) ≠ 0)
    (hw : range w ⊆ hull {z}) :
    AlgebraicIndependent (hull {z}) y := by
  let v := fun _ : Unit => z
  let s := Sum.elim y v
  have sub : {z} ⊆ range s := singleton_subset_iff.mpr ⟨.inr (),rfl⟩
  have he : range w ⊆ hull (range s) := by
    rw [hull_eq] at hw ⊢
    exact hw.trans ((geom (H a)).closure_mono sub)
  have hr := ax_bound ax hy hd hi hn he (by rintro _ ⟨i,rfl⟩; exact hull_sub _ ⟨.inl i,rfl⟩)
  have ht : AlgebraicIndependent ℂ s := full_tuple (by simpa [mk_sum] using hr)
  exact extend_base (z := z) (y := y) ht
end EAC.ResultI.Count.HP.Path
end
