import Plan
import Local

/-! The flat branch of Least-Supports, lines 1138–1153. -/

open Set Function Filter
open scoped Topology

namespace LS

variable {J : Type} {Y : Type*} {f : X J → Y} {j : J} {U W : Set (X J)}
    {s : Finset (X J)} {D : Finset (J × ℕ)}

/-- The allocated column is a singleton. Every current translate is in a flat patch
for that column, with a cutoff allowed to depend on the patch. -/
def flatCol (f : X J → Y) (A : Finset J) : Set (X J) :=
  {x | ∃ j, A = {j} ∧ x ∈ good f j}

/-- A single output cell, with a flat neighbourhood at its row. -/
def flatCell (f : X J → Y) (D : Finset (J × ℕ)) : Set (X J) :=
  {x | ∃ j m V, D = {(j,m)} ∧ x ∈ V ∧ Flat f j m V}

theorem flat_column (hW : Patch W) (h : Covers s W U) (hU : U ⊆ closure (good f j)) :
    ∃ V, Patch V ∧ V ⊆ W ∧ Covers s V (flatCol f {j}) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨W,hW,Subset.rfl,by simp [Covers]⟩
  | @insert z s _ ih =>
    obtain ⟨V,hV,hVW,hS⟩ := ih (fun a ha => h a (Finset.mem_insert_of_mem ha))
    obtain ⟨x,hx⟩ := hV.2
    have hz : x ∈ closure ((fun y => y + z) ⁻¹' good f j) :=
      (isOpenMap_add_right z).preimage_closure_subset_closure_preimage
        (hU (h z (Finset.mem_insert_self _ _) x (hVW hx)))
    let V' := V ∩ (fun y => y + z) ⁻¹' good f j
    have hp : Patch V' :=
      ⟨hV.1.inter ((isOpen_good f j).preimage (continuous_id.add continuous_const)),
        mem_closure_iff.mp hz V hV.1 hx⟩
    refine ⟨V',hp,inter_subset_left.trans hVW,?_⟩
    intro a ha y hy
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ⟨j,rfl,hy.2⟩
    · exact hS a ha y hy.1

/-- Simultaneously go above all current cutoffs and all previously used rows.
The flat neighbourhoods are obtained on a single smaller base patch. -/
theorem flat_cell {A : Finset J} (K : Finset (J × ℕ))
    (hs : s.Nonempty) (hW : Patch W) (h : Covers s W (flatCol f A)) :
    ∃ D, Disjoint D K ∧ (∀ d ∈ D, d.1 ∈ A) ∧
      ∃ V, Patch V ∧ V ⊆ W ∧ Covers s V (flatCell f D) := by
  obtain ⟨z,hz⟩ := hs
  obtain ⟨x,hx⟩ := hW.2
  obtain ⟨j,rfl,_⟩ := h z hz x hx
  have hi : ∀ᶠ n : ℕ in atTop, ∀ z ∈ s, ∀ᶠ y in 𝓝 x, y + z ∈ flatCell f {(j,n)} := by
    apply (eventually_all_finset s).mpr
    intro t ht
    obtain ⟨k,hk,m,V,hV,hF⟩ := h t ht x hx
    obtain rfl := Finset.singleton_inj.mp hk
    filter_upwards [eventually_ge_atTop m] with n hn
    have ht' : Continuous (fun y : X J => y + t) := continuous_id.add continuous_const
    exact (ht'.continuousAt.eventually (hF.1.eventually_mem hV)).mono
      fun y hy => ⟨j,n,V,rfl,hy,hF.mono hn⟩
  obtain ⟨n,hn,hgt⟩ := (hi.and (eventually_gt_atTop (K.sup Prod.snd))).exists
  obtain ⟨V,hV,hVo,hxV⟩ := mem_nhds_iff.mp ((eventually_all_finset s).mpr hn)
  refine ⟨{(j,n)},?_,?_,W ∩ V,⟨hW.1.inter hVo, x,hx,hxV⟩,inter_subset_left,
    fun t ht y hy => hV hy.2 t ht⟩
  · exact Finset.disjoint_singleton_left.mpr fun hk =>
      not_le_of_gt hgt (Finset.le_sup (f := Prod.snd) hk)
  · simp

variable [Countable J] [TopologicalSpace Y] [T2Space Y]

/-- Shrink each translate in turn. The finitely many tests hold uniformly
throughout the remaining base patch on one neighbourhood of zero. -/
theorem flat_uniform (hf : Continuous f) (hW : Patch W) (h : Covers s W (flatCell f D)) :
    ∃ V, Patch V ∧ V ⊆ W ∧
      ∀ᶠ u : H D in 𝓝 0, ∀ z ∈ s, ∀ a ∈ V, f (a + z + u.val) = f (a + z) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨W,hW,Subset.rfl,by simp⟩
  | @insert z s _ ih =>
    obtain ⟨V,hV,hVW,hs⟩ := ih (fun t ht => h t (Finset.mem_insert_of_mem ht))
    obtain ⟨x,hx⟩ := hV.2
    obtain ⟨j,m,T,hD,hxT,hF⟩ := h z (Finset.mem_insert_self _ _) x (hVW hx)
    have hd : D ⊆ block j m (m+1) := by simp [hD]
    let τ := fun y : X J => y + z
    obtain ⟨R,hRo,hRn,hRT,hr⟩ := flat_shrink hf hF
      (((isOpenMap_add_right z) V hV.1).inter hF.1)
      ⟨x+z,⟨x,hx,rfl⟩,hxT⟩ inter_subset_right hd (Nat.lt_succ_self m)
    obtain ⟨b,hb⟩ := hRn
    obtain ⟨a,ha,rfl⟩ := (hRT hb).1
    have hp : Patch (V ∩ τ ⁻¹' R) :=
      ⟨hV.1.inter (hRo.preimage (continuous_id.add continuous_const)),a,ha,hb⟩
    refine ⟨_,hp,inter_subset_left.trans hVW,?_⟩
    filter_upwards [hs,hr] with u hu hu'
    intro t ht y hy
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hu' _ hy.2
    · exact hu t ht y hy.1

theorem flat_split (hf : Continuous f) (hs : s.Nonempty) (hW : Patch W)
    (h : Covers s W (flatCell f D)) : Split f True s W D := by
  obtain ⟨V,hV,hVW,hu⟩ := flat_uniform hf hW h
  obtain ⟨x,hx⟩ := hV.2
  obtain ⟨z,hz⟩ := hs
  obtain ⟨j,m,_,hD,_,_⟩ := h z hz x (hVW hx)
  have hd : D.Nonempty := hD.symm ▸ Finset.singleton_nonempty _
  have hw : ∀ᶠ u : H D in 𝓝 0, x + u.val ∈ W := by
    have hc : Continuous (fun u : H D => x + u.val) :=
      continuous_const.add continuous_subtype_val
    exact hc.continuousAt.eventually (hW.1.eventually_mem (by simpa using hVW hx))
  obtain ⟨u,hne,heq,hxW⟩ := ((small_nonzero hd).and_eventually (hu.and hw)).exists
  refine ⟨u,hne,V ∩ (fun a => a + u.val) ⁻¹' W,
    ⟨hV.1.inter (hW.1.preimage (continuous_id.add continuous_const)),x,hx,hxW⟩,
    inter_subset_left.trans hVW,fun _ ha => ha.2,?_,fun hn => (hn trivial).elim⟩
  exact fun _ t ht a ha => heq t ht a ha.1

/-- A flat plan for both shapes of column set. In the singleton case the only
column allocation has no previously occupied column. -/
theorem flat_plan [Nonempty J] (hf : Continuous f) (hU : Patch U)
    (hall : ∀ K : Finset J, (Finite J → K = ∅) → ∃ j ∉ K, U ⊆ closure (good f j)) :
    Nonempty (Plan f True) := by
  refine ⟨⟨U,hU,flatCol f,flatCell f,?_,?_,?_⟩⟩
  · intro s W K _ hW h hK
    obtain ⟨j,hj,hUj⟩ := hall K hK
    exact ⟨{j},Finset.disjoint_singleton_left.mpr hj,flat_column hW h hUj⟩
  · exact fun _ _ _ K hs hW h => flat_cell K hs hW h
  · exact fun _ _ _ hs hW h => flat_split hf hs hW h

end LS
