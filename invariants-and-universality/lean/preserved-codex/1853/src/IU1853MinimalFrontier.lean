import IU1853BadMonotonicity
import IU1853ConeDensity
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken.HL

variable {ι : Type} {a b : ℕ → ℕ} {P : (ι → BinNode) → BinNode → Prop}
    {E : BinNode → ℕ → Prop} {k : ℕ} {X : Set BinNode}

/-- The threshold and dense restriction are part of the minimization in (1). -/
def FrontierTest (a b : ℕ → ℕ) (P : (ι → BinNode) → BinNode → Prop)
    (E : BinNode → ℕ → Prop) (k : ℕ) (X : Set BinNode) (D : Set (ι → BinNode)) : Prop :=
  D ⊆ vectorLevel a k ∧ ∃ n₀ : ℕ, ∃ Y ⊆ X, Somewhere b Y ∧
    ∀ n ≥ n₀, ∀ y ∈ Y, Bad a P E k n y → ∃ r ∈ D, Avoid a P E n r y

theorem minimal_frontier [Finite ι] (hx : Somewhere b X) :
    ∃ D, FrontierTest a b P E k X D ∧ ∀ D' ⊂ D, ¬ FrontierTest a b P E k X D' := by
  classical
  let F := {D | FrontierTest a b P E k X D}
  have hf : F.Finite :=
    (vectorLevel_finite (ι := ι) a k).powerset.subset (fun _ h => h.1)
  have hne : F.Nonempty :=
    ⟨vectorLevel a k,subset_rfl,0,X,subset_rfl,hx,fun _ _ _ _ h => h.exists_avoid⟩
  obtain ⟨D,hD,hmin⟩ := Set.exists_min_image F Set.ncard hf hne
  refine ⟨D,hD,?_⟩
  intro D' hsub ht
  exact (Set.ncard_lt_ncard hsub ((vectorLevel_finite a k).subset hD.1)).not_ge (hmin D' ht)

/-- If one cone has no witnesses over u, delete it and raise the
threshold. Both failures at the later depth restrict to the earlier depth. -/
theorem delete_missing_cone (ha : StrictMono a)
    {D : Set (ι → BinNode)} {n₀ : ℕ} {Y : Set BinNode}
    (hd : D ⊆ vectorLevel a k) (hy : Y ⊆ X) (htree : ∀ y ∈ Y, InTree b y)
    (hcover : ∀ n ≥ n₀, ∀ y ∈ Y, Bad a P E k n y → ∃ r ∈ D, Avoid a P E n r y)
    {t u : BinNode} (ht : DenseAbove b Y t) (hu : InTree b u) (htu : t <+: u)
    {r : ι → BinNode} {n : ℕ}
    (hmiss : ¬ ∃ y ∈ {y | y ∈ Y ∧ Bad a P E k n y ∧ Avoid a P E n r y}, u <+: y) :
    FrontierTest a b P E k X (D \ {r}) := by
  refine ⟨sdiff_subset.trans hd,max n₀ n,{y | y ∈ Y ∧ u <+: y},fun _ h => hy h.1,
    Somewhere.restrict_cone htree ht hu htu,?_⟩
  intro m hm y hy' hb
  obtain ⟨r',hr',hav⟩ := hcover m ((le_max_left _ _).trans hm) y hy'.1 hb
  refine ⟨r',⟨hr',?_⟩,hav⟩
  intro he
  have hnm : n ≤ m := (le_max_right _ _).trans hm
  have hEq : r' = r := he
  subst r'
  exact hmiss ⟨y,⟨hy'.1,hb.mono ha hnm,hav.mono ha hnm⟩,hy'.2⟩

/-- Lemma 3.15, (1) and (2), with the full finite minimal frontier.
Every element persists at every depth throughout a common cone.
The restriction lies entirely inside that cone. -/
theorem persistent_frontier [Finite ι] (ha : StrictMono a) (hb : StrictMono b)
    (hx : Somewhere b X) (hf : ¬ SectionConclusion a b P E k X) :
    ∃ D : Set (ι → BinNode), D.Finite ∧ D.Nonempty ∧ D ⊆ vectorLevel a k ∧
      (∀ D' ⊂ D, ¬ FrontierTest a b P E k X D') ∧
      ∃ n₀ : ℕ, ∃ Y ⊆ X, Somewhere b Y ∧
        (∀ n ≥ n₀, ∀ y ∈ Y, Bad a P E k n y → ∃ r ∈ D, Avoid a P E n r y) ∧
        ∃ l ≥ k, ∃ t : BinNode, t.length = b l ∧ (∀ y ∈ Y,t <+: y) ∧
          DenseAbove b Y t ∧ ∀ r ∈ D, ∀ n : ℕ,
            DenseAbove b {y | y ∈ Y ∧ Bad a P E k n y ∧ Avoid a P E n r y} t := by
  obtain ⟨D,⟨hd,n₀,Y,hy,hs,hcover⟩,hmin⟩ :=
    minimal_frontier (a := a) (P := P) (E := E) (k := k) hx
  obtain ⟨l,hl,t,ht,hden⟩ := hs.dense_at_larger hb k
  have htree : InTree b t := ⟨l,ht⟩
  obtain ⟨y,⟨hy',hbad⟩,_⟩ :=
    failure_bad_dense hf hy hs.1 hden n₀ t htree List.prefix_rfl
  obtain ⟨r,hr,_⟩ := hcover n₀ le_rfl y hy' hbad
  refine ⟨D,(vectorLevel_finite a k).subset hd,⟨r,hr⟩,hd,hmin,n₀,
    {y | y ∈ Y ∧ t <+: y},fun _ h => hy h.1,
    Somewhere.restrict_cone hs.1 hden htree List.prefix_rfl,
    fun n hn z hz => hcover n hn z hz.1,l,hl,t,ht,fun _ h => h.2,?_,?_⟩
  · intro u hu htu
    obtain ⟨z,hz,huz⟩ := hden u hu htu
    exact ⟨z,⟨hz,htu.trans huz⟩,huz⟩
  · intro s hsd n u hu htu
    by_contra hmiss
    have hstrict : D \ {s} ⊂ D :=
      ⟨sdiff_subset,fun h => (h hsd).2 (mem_singleton s)⟩
    apply hmin _ hstrict
    apply delete_missing_cone (n := n) ha hd hy hs.1 hcover hden hu htu
    rintro ⟨z,⟨hz,hbad',hav⟩,huz⟩
    exact hmiss ⟨z,⟨⟨hz,htu.trans huz⟩,hbad',hav⟩,huz⟩

#print axioms minimal_frontier
#print axioms delete_missing_cone
#print axioms persistent_frontier

end InvariantsUniversality.Return.CountableSeparation.Milliken.HL
