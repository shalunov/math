import Local
import Plan

/-! The nonflat branch of ls:injective. Assign a finite union of witnesses
over the current partial sums, and separate all siblings in one split. -/

open Set Filter
open scoped Topology

namespace LS
namespace Nonflat

variable {J : Type} {Y : Type*} {f : X J → Y}
variable {s : Finset (X J)} {U W : Set (X J)} {D : Finset (J × ℕ)}

def col (f : X J → Y) (A : Finset J) : Set (X J) :=
  {x | ∃ j ∈ A, x ∈ bad f j}

def cell (f : X J → Y) (D : Finset (J × ℕ)) : Set (X J) :=
  {x | ∃ E ⊆ D, ∃ V, x ∈ V ∧ IsOpen V ∧ IsMeagre (V ∩ L f E)}

/-- Use one patch for the base and a finite union of the choices for its translates. -/
theorem allocate {α : Type} {P : α → Prop} {R : Set (X J)}
    {F : Finset α → Set (X J)} (hF : Monotone F)
    (step : ∀ T, Patch T → T ⊆ R → ∃ B : Finset α, (∀ b ∈ B, P b) ∧
      ∃ N, Patch N ∧ N ⊆ T ∧ N ⊆ F B)
    (hw : Patch W) (hc : Covers s W R) :
    ∃ A : Finset α, (∀ a ∈ A, P a) ∧ ∃ V, Patch V ∧ V ⊆ W ∧ Covers s V (F A) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨∅, by simp, W, hw, subset_rfl, by simp [Covers]⟩
  | @insert z s _ ih =>
    obtain ⟨A, ha, V, hv, hvw, hcv⟩ :=
      ih (fun y hy => hc y (Finset.mem_insert_of_mem hy))
    let T := (· + z) '' V
    have ht : Patch T := ⟨isOpenMap_add_right z _ hv.1, hv.2.image _⟩
    have htr : T ⊆ R := by
      rintro _ ⟨a, hav, rfl⟩
      exact hc z (Finset.mem_insert_self _ _) a (hvw hav)
    obtain ⟨B, hb, N, hn, hnt, hnb⟩ := step T ht htr
    obtain ⟨x, hx⟩ := hn.2
    obtain ⟨a, hav, rfl⟩ := hnt hx
    refine ⟨A ∪ B, ?_, V ∩ (· + z) ⁻¹' N,
      ⟨hv.1.inter (hn.1.preimage (continuous_id.add continuous_const)), ⟨a, hav, hx⟩⟩,
      inter_subset_left.trans hvw, ?_⟩
    · intro b h
      exact (Finset.mem_union.mp h).elim (ha b) (hb b)
    · intro y hy b hb'
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact hF (show B ⊆ A ∪ B from Finset.subset_union_right) (hnb hb'.2)
      · exact hF (show A ⊆ A ∪ B from Finset.subset_union_left) (hcv y hy' b hb'.1)

theorem allocCol
    (hall : ∀ T, Patch T → T ⊆ U → ∀ K : Finset J, (Finite J → K = ∅) →
      ∃ j ∉ K, ∃ x ∈ T, x ∈ bad f j)
    (hw : Patch W) (hc : Covers s W U) {K : Finset J} (hk : Finite J → K = ∅) :
    ∃ A, Disjoint A K ∧ ∃ V, Patch V ∧ V ⊆ W ∧ Covers s V (col f A) := by
  have hm : Monotone (col f) := by
    rintro A B h x ⟨j, hj, hx⟩
    exact ⟨j, h hj, hx⟩
  simp only [Finset.disjoint_left]
  apply allocate (P := fun j => j ∉ K) hm _ hw hc
  intro T ht htu
  obtain ⟨j, hj, x, hx, hxj⟩ := hall T ht htu K hk
  refine ⟨{j}, by simpa, T ∩ bad f j, ⟨ht.1.inter (isOpen_bad f j), ⟨x, hx, hxj⟩⟩,
    inter_subset_left, fun _ hy => ⟨j, Finset.mem_singleton_self _, hy.2⟩⟩

variable [TopologicalSpace Y] [T2Space Y]

theorem allocCell [Countable J] (hf : Continuous f) (hw : Patch W)
    {A : Finset J} (hc : Covers s W (col f A)) (K : Finset (J × ℕ)) :
    ∃ D, Disjoint D K ∧ (∀ d ∈ D, d.1 ∈ A) ∧ ∃ V, Patch V ∧ V ⊆ W ∧ Covers s V (cell f D) := by
  have hm : Monotone (cell f) := by
    rintro D B h x ⟨E, he, h'⟩
    exact ⟨E, he.trans h, h'⟩
  let P := fun d : J × ℕ => d ∉ K ∧ d.1 ∈ A
  have step : ∀ T, Patch T → T ⊆ col f A → ∃ B : Finset (J × ℕ), (∀ b ∈ B, P b) ∧
      ∃ N, Patch N ∧ N ⊆ T ∧ N ⊆ cell f B := by
    intro T ht hta
    obtain ⟨x, hx⟩ := ht.2
    obtain ⟨j, hj, hxj⟩ := hta hx
    let m := K.sup Prod.snd + 1
    obtain ⟨n, _, V, hv, hvn, hvt, hvme⟩ := nonflat_shrink hf
      (ht.1.inter (isOpen_bad f j)) ⟨x, hx, hxj⟩ inter_subset_right m
    refine ⟨block j m n, ?_, V, ⟨hv, hvn⟩, hvt.trans inter_subset_left,
      fun _ hy => ⟨_, Finset.Subset.refl _, V, hy, hv, hvme⟩⟩
    intro d hd
    obtain ⟨hdj, hdm, _⟩ := mem_block.mp hd
    refine ⟨fun hdk => ?_, hdj.symm ▸ hj⟩
    exact (Nat.not_succ_le_self _) (hdm.trans (Finset.le_sup hdk))
  obtain ⟨D, hd, h⟩ := allocate hm step hw hc
  exact ⟨D, Finset.disjoint_left.mpr fun _ h' => (hd _ h').1, fun d h' => (hd d h').2, h⟩

omit [T2Space Y] in
theorem avoid_one (hf : Continuous f) {z : X J}
    (hc : ∀ a ∈ W, a + z ∈ cell f D)
    {R : Set (X J × H D)} (hr : Patch R) (hw : ∀ p ∈ R, p.1 ∈ W) :
    ∃ p ∈ R, f (p.1 + z + p.2.val) ≠ f (p.1 + z) := by
  obtain ⟨⟨a,u⟩, h⟩ := hr.2
  obtain ⟨E, he, V, hx, hv, hm⟩ := hc _ (hw _ h)
  obtain ⟨B, T, hb, ha, ht, hu, hsub⟩ := mem_nhds_prod_iff'.mp (hr.1.mem_nhds h)
  have hb' : IsOpen ((· + z) '' B ∩ V) := (isOpenMap_add_right z B hb).inter hv
  obtain ⟨_, ⟨⟨b, hbb, rfl⟩, _⟩, v, htv, hne⟩ :=
    avoid hf hm he hb' ⟨_, ⟨a, ha, rfl⟩, hx⟩ inter_subset_right ht ⟨u, hu⟩
  exact ⟨(b,v), hsub ⟨hbb, htv⟩, hne⟩

theorem avoid_all (hf : Continuous f) (hc : Covers s W (cell f D))
    {R : Set (X J × H D)} (hr : Patch R) (hw : ∀ p ∈ R, p.1 ∈ W) :
    ∃ p ∈ R, ∀ z ∈ s, f (p.1 + z + p.2.val) ≠ f (p.1 + z) := by
  classical
  induction s using Finset.induction_on generalizing R with
  | empty =>
    obtain ⟨p, hp⟩ := hr.2
    exact ⟨p, hp, by simp⟩
  | @insert z s _ ih =>
    let G : Set (X J × H D) := {p | f (p.1 + z + p.2.val) ≠ f (p.1 + z)}
    have hg : IsOpen G :=
      isOpen_ne_fun (hf.comp ((continuous_fst.add continuous_const).add
        (continuous_subtype_val.comp continuous_snd))) (hf.comp (continuous_fst.add continuous_const))
    obtain ⟨p, hp, hpg⟩ := avoid_one hf (hc z (Finset.mem_insert_self _ _)) hr hw
    have hrg : Patch (R ∩ G) := ⟨hr.1.inter hg, ⟨p, hp, hpg⟩⟩
    obtain ⟨q, hq, hq'⟩ := ih (fun y hy => hc y (Finset.mem_insert_of_mem hy))
      hrg (fun q hq => hw q hq.1)
    refine ⟨q, hq.1, fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact hq.2
    · exact hq' y hy'

theorem split (hf : Continuous f) (hs : s.Nonempty)
    (hw : Patch W) (hc : Covers s W (cell f D)) : Split f False s W D := by
  obtain ⟨a, ha⟩ := hw.2
  let R : Set (X J × H D) := {p | p.1 ∈ W ∧ p.1 + p.2.val ∈ W}
  have hr : Patch R := by
    refine ⟨(hw.1.preimage continuous_fst).inter (hw.1.preimage
      (continuous_fst.add (continuous_subtype_val.comp continuous_snd))), (a,0), ha, ?_⟩
    change a + 0 ∈ W
    rwa [add_zero]
  obtain ⟨⟨b,u⟩, ⟨hb, hbu⟩, hne⟩ := avoid_all hf hc hr (fun _ h => h.1)
  have hu : u.val ≠ 0 := by
    intro h
    obtain ⟨z, hz⟩ := hs
    apply hne z hz
    change f (b + z + u.val) = f (b + z)
    rw [h, add_zero]
  have hev : ∀ᶠ p : X J × X J in 𝓝 (b,b), ∀ z ∈ s,
      f (p.1 + z + u.val) ≠ f (p.2 + z) := by
    apply s.eventually_all.mpr
    intro z hz
    exact (isOpen_ne_fun (hf.comp ((continuous_fst.add continuous_const).add continuous_const))
      (hf.comp (continuous_snd.add continuous_const))).mem_nhds (hne z hz)
  obtain ⟨N, M, hn, hbn, hm, hbm, hsub⟩ := mem_nhds_prod_iff'.mp hev
  let V := (W ∩ (· + u.val) ⁻¹' W) ∩ (N ∩ M)
  have hv : Patch V :=
    ⟨(hw.1.inter (hw.1.preimage (continuous_id.add continuous_const))).inter (hn.inter hm),
      b, ⟨hb, hbu⟩, hbn, hbm⟩
  refine ⟨u, hu, V, hv, fun _ h => h.1.1, fun _ h => h.1.2, False.elim, ?_⟩
  intro _ z hz x hx y hy
  exact hsub (show (x,y) ∈ N ×ˢ M from ⟨hx.2.1, hy.2.2⟩) z hz

end Nonflat

theorem nonflat_plan {J : Type} [Countable J]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f : X J → Y}
    (hf : Continuous f) {U : Set (X J)} (hU : Patch U)
    (hall : ∀ W, Patch W → W ⊆ U → ∀ K : Finset J, (Finite J → K = ∅) →
      ∃ j ∉ K, ∃ x ∈ W, x ∈ bad f j) : Nonempty (Plan f False) :=
  ⟨{ U := U
     patch := hU
     col := Nonflat.col f
     cell := Nonflat.cell f
     allocCol := fun _ _ _ _ hw hc hk => Nonflat.allocCol hall hw hc hk
     allocCell := fun _ _ _ K _ hw hc => Nonflat.allocCell hf hw hc K
     split := fun _ _ _ hs hw hc => Nonflat.split hf hs hw hc }⟩

end LS
