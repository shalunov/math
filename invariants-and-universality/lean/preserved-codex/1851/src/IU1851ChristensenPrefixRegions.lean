import IU1851OriginalBorelAccumulationHyperspace
import Mathlib.Topology.GDelta.Basic
import Mathlib.Data.Fin.Tuple.Basic

open Set Filter Function MeasureTheory TopologicalSpace
open scoped Topology

namespace InvariantsUniversality.Return.CountableSeparation

abbrev BaireCode := ℕ → ℕ

def ExtendsWord {n : ℕ} (s : Fin n → ℕ) (z : BaireCode) : Prop :=
  ∀ k : Fin n, z k.val=s k

theorem extendsWord_snoc {n : ℕ} {s : Fin n → ℕ} {z : BaireCode} (h : ExtendsWord s z) :
    ExtendsWord (Fin.snoc s (z n)) z := by
  intro k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp only [Fin.val_last,Fin.snoc_last]
  · simpa only [Fin.val_castSucc,Fin.snoc_castSucc] using h i

theorem extendsWord_of_snoc {n : ℕ} {s : Fin n → ℕ} {a : ℕ} {z : BaireCode}
    (h : ExtendsWord (Fin.snoc s a) z) : ExtendsWord s z := by
  intro k
  simpa only [Fin.val_castSucc,Fin.snoc_castSucc] using h k.castSucc

/-- Literal local compact-domination predicate of the printed proof.
Different compact sets inside the one neighborhood may use different
Baire codes, and those codes must extend the specified actual prefix. -/
def prefixRegion (H : Set Cantor) (Φ : BaireCode→CompactHitCode)
    {n : ℕ} (s : Fin n→ℕ) : Set Cantor :=
  {p | p∈H ∧ ∃ O : Set Cantor, IsOpen O ∧ p∈O ∧
    ∀ F : Set Cantor, IsCompact F → F⊆H∩O →
      ∃ z, ExtendsWord s z ∧ F⊆decodeCompactHit (Φ z)}

theorem prefixRegion_relative_open {H : Set Cantor} {Φ : BaireCode→CompactHitCode}
    {n : ℕ} {s : Fin n→ℕ} {p : Cantor} (hp : p∈prefixRegion H Φ s) :
    ∃ O : Set Cantor, IsOpen O ∧ p∈O ∧ H∩O⊆prefixRegion H Φ s := by
  obtain ⟨_,O,hO,hpO,hDom⟩ := hp
  exact ⟨O,hO,hpO,fun _ hx => ⟨hx.1,O,hO,hx.2,hDom⟩⟩

theorem prefixRegion_emptyWord {H : Set Cantor} {Φ : BaireCode→CompactHitCode}
    (hΦ : range Φ=compactCodesOf H) (s : Fin 0→ℕ) :
    prefixRegion H Φ s=H := by
  apply Set.Subset.antisymm
  · exact fun _ h => h.1
  · intro p hp
    refine ⟨hp,univ,isOpen_univ,mem_univ _,?_⟩
    intro F hF hFH
    have hS : compactHitCode F∈compactCodesOf H := ⟨F,⟨hF,hFH.trans inter_subset_left⟩,rfl⟩
    have hR : compactHitCode F∈range Φ := hΦ.symm ▸ hS
    obtain ⟨z,hz⟩ := hR
    refine ⟨z,fun k => Fin.elim0 k,?_⟩
    rw [hz,decodeCompactHit_compactHitCode hF.isClosed]

/-- The compact gluing in the prefix argument is the actual union of
the compact counterexamples with their common limit point. -/
theorem isCompact_insert_iUnion_of_prefixBound (p : Cantor) (F : ℕ→Set Cantor)
    (hF : ∀ n, IsCompact (F n)) (hNear : ∀ n, F n⊆prefixNeighborhood p n) :
    IsCompact (insert p (⋃ n,F n)) := by
  classical
  apply IsClosed.isCompact
  apply isClosed_of_closure_subset
  intro q hq
  by_cases he : q=p
  · exact Or.inl he
  have hDiff : ∃ k, q k≠p k := by
    by_contra hn
    apply he
    funext k
    exact not_not.1 (fun h => hn ⟨k,h⟩)
  obtain ⟨k,hk⟩ := hDiff
  let V := coordCylinder k (q k)
  let G := ⋃ n∈{n : ℕ | n ≤ k}, F n
  have hG : IsClosed G := (finite_le_nat k).isClosed_biUnion fun n _ => (hF n).isClosed
  by_cases hqG : q∈G
  · obtain ⟨n,hn⟩ := mem_iUnion.1 hqG
    exact Or.inr (mem_iUnion.2 ⟨n,(mem_iUnion.1 hn).2⟩)
  · have hV : IsClopen V := isClopen_coordCylinder _ _
    have hqV : q∈V := rfl
    obtain ⟨y,⟨hyV,hyG⟩,hyT⟩ := mem_closure_iff.1 hq (V\G)
      (hV.isOpen.sdiff hG) ⟨hqV,hqG⟩
    rcases hyT with hp | hy
    · subst y
      exact False.elim (hk (show p k=q k from hyV).symm)
    · obtain ⟨n,hn⟩ := mem_iUnion.1 hy
      have hkn : k<n := by
        by_contra hn'
        exact hyG (mem_iUnion.2 ⟨n,mem_iUnion.2 ⟨le_of_not_gt hn',hn⟩⟩)
      have hyK : y k=p k := (hNear n hn) k hkn
      have hyQ : y k=q k := hyV
      exact False.elim (hk (hyQ.symm.trans hyK))

theorem prefixRegion_eq_union_children {H : Set Cantor} {Φ : BaireCode→CompactHitCode}
    {n : ℕ} (s : Fin n→ℕ) :
    prefixRegion H Φ s = ⋃ a : ℕ,prefixRegion H Φ (Fin.snoc s a) := by
  classical
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨hpH,O,oO,pO,hDom⟩ := hp
    by_contra hn
    have hBad (a : ℕ) : p∉prefixRegion H Φ (Fin.snoc s a) :=
      fun h => hn (mem_iUnion.2 ⟨a,h⟩)
    have hFail (a : ℕ) : ∃ F : Set Cantor, IsCompact F ∧
        F⊆H∩(O∩prefixNeighborhood p a) ∧
        ∀ z, ExtendsWord (Fin.snoc s a) z → ¬ F⊆decodeCompactHit (Φ z) := by
      by_contra hNo
      apply hBad a
      refine ⟨hpH,O∩prefixNeighborhood p a,oO.inter (isOpen_prefixNeighborhood p a),
        ⟨pO,fun _ _ => rfl⟩,?_⟩
      intro F hF hSF
      by_contra hz
      exact hNo ⟨F,hF,hSF,fun z hs hS => hz ⟨z,hs,hS⟩⟩
    choose F hF hSub hReject using hFail
    let K := insert p (⋃ a,F a)
    have hK : IsCompact K := isCompact_insert_iUnion_of_prefixBound p F hF
      (fun a x hx => (hSub a hx).2.2)
    have hKS : K⊆H∩O := by
      intro q hq
      rcases hq with hqp | hq'
      · subst q
        exact ⟨hpH,pO⟩
      · obtain ⟨a,ha⟩ := mem_iUnion.1 hq'
        exact ⟨(hSub a ha).1,(hSub a ha).2.1⟩
    obtain ⟨z,hz,hSmall⟩ := hDom K hK hKS
    have hIts : F (z n)⊆decodeCompactHit (Φ z) :=
      fun x hx => hSmall (mem_insert_of_mem _ (mem_iUnion.2 ⟨z n,hx⟩))
    exact hReject (z n) z (extendsWord_snoc hz) hIts
  · intro p hp
    obtain ⟨a,hpH,O,hO,hpO,hDom⟩ := mem_iUnion.1 hp
    exact ⟨hpH,O,hO,hpO,fun F hF hS => by
      obtain ⟨z,hz,hSub⟩ := hDom F hF hS
      exact ⟨z,extendsWord_of_snoc hz,hSub⟩⟩

#print axioms prefixRegion_emptyWord
#print axioms prefixRegion_eq_union_children

end InvariantsUniversality.Return.CountableSeparation
