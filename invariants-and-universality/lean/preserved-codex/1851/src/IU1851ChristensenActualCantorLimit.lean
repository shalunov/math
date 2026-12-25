import IU1851ChristensenClopenChildPartition
import IU1851OriginalFrechetCompactCoverEquality

open Set Filter Function MeasureTheory TopologicalSpace
open scoped Topology Cardinal

namespace InvariantsUniversality.Return.CountableSeparation

universe u

variable {H : Set Cantor} {Φ : BaireCode→CompactHitCode}

def prefixRoot (hΦ : range Φ=compactCodesOf H) : PrefixNode H Φ 0 where
  region := univ
  clopen := isClopen_univ
  word := Fin.elim0
  good := by
    rw [prefixRegion_emptyWord hΦ]
    exact inter_subset_left

noncomputable def prefixNodeAt (hΦ : range Φ=compactCodesOf H) :
    (n : ℕ) → (Fin n→ℕ) → PrefixNode H Φ n
  | 0, _ => prefixRoot hΦ
  | n+1, a => (prefixNodeAt hΦ n (fun j => a j.castSucc)).child (a (Fin.last n))

noncomputable def prefixLevel (hΦ : range Φ=compactCodesOf H) (n : ℕ) : Set Cantor :=
  ⋃ a : Fin n→ℕ,(prefixNodeAt hΦ n a).region

theorem isOpen_prefixLevel (hΦ : range Φ=compactCodesOf H) (n : ℕ) :
    IsOpen (prefixLevel hΦ n) :=
  isOpen_iUnion fun a => (prefixNodeAt hΦ n a).clopen.isOpen

theorem prefixNodeAt_unique (hΦ : range Φ=compactCodesOf H) {p : Cantor} (n : ℕ)
    (a b : Fin n→ℕ) (ha : p∈(prefixNodeAt hΦ n a).region)
    (hb : p∈(prefixNodeAt hΦ n b).region) : a=b := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    let a' : Fin n→ℕ := fun j => a j.castSucc
    let b' : Fin n→ℕ := fun j => b j.castSucc
    change p∈((prefixNodeAt hΦ n a').child (a (Fin.last n))).region at ha
    change p∈((prefixNodeAt hΦ n b').child (b (Fin.last n))).region at hb
    have e : a'=b' := ih a' b'
      ((prefixNodeAt hΦ n a').child_subset _ ha)
      ((prefixNodeAt hΦ n b').child_subset _ hb)
    have hLast : a (Fin.last n)=b (Fin.last n) := by
      rw [e] at ha
      exact (prefixNodeAt hΦ n b').child_unique ha hb
    funext j
    exact Fin.lastCases (motive:=fun i => a i=b i) hLast (fun i => congrFun e i) j

theorem subset_prefixLevel (hΦ : range Φ=compactCodesOf H) (n : ℕ) : H⊆prefixLevel hΦ n := by
  intro p hp
  induction n with
  | zero =>
    exact mem_iUnion.2 ⟨Fin.elim0,mem_univ _⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := mem_iUnion.1 ih
    obtain ⟨k,hk⟩ := (prefixNodeAt hΦ n a).exists_child_cover ⟨hp,ha⟩
    let b : Fin (n+1)→ℕ := Fin.snoc a k
    have hInit : (fun i : Fin n => b i.castSucc)=a := by
      funext i
      simp only [b,Fin.snoc_castSucc]
    have hLast : b (Fin.last n)=k := by simp only [b,Fin.snoc_last]
    apply mem_iUnion.2
    refine ⟨b,?_⟩
    change p∈((prefixNodeAt hΦ n (fun j => b j.castSucc)).child (b (Fin.last n))).region
    rwa [hInit,hLast]

/-- The original branch argument. A survivor outside H is impossible:
the same coherent child indices select actual compact codes, and
closed incidence puts the limit in a compact subset of H. -/
theorem iInter_prefixLevel_eq (hΦ : range Φ=compactCodesOf H) (hCont : Continuous Φ) :
    (⋂ n,prefixLevel hΦ n)=H := by
  classical
  apply Set.Subset.antisymm
  · intro p hp
    have existsPath (n : ℕ) : ∃ a : Fin n→ℕ,p∈(prefixNodeAt hΦ n a).region :=
      mem_iUnion.1 (mem_iInter.1 hp n)
    choose a ha using existsPath
    let N (n : ℕ) := prefixNodeAt hΦ n (a n)
    let k (n : ℕ) := a (n+1) (Fin.last n)
    have hInit (n : ℕ) : (fun i : Fin n => a (n+1) i.castSucc)=a n := by
      have hpNext : p∈((prefixNodeAt hΦ n (fun i => a (n+1) i.castSucc)).child (k n)).region :=
        ha (n+1)
      exact prefixNodeAt_unique hΦ n _ _
        ((prefixNodeAt hΦ n (fun i => a (n+1) i.castSucc)).child_subset _ hpNext) (ha n)
    have hStep (n : ℕ) : N (n+1)=(N n).child (k n) := by
      change (prefixNodeAt hΦ n (fun i => a (n+1) i.castSucc)).child (k n) = _
      rw [hInit n]
    let z : BaireCode := fun n => PrefixNode.childDigit (k n)
    have hWord (n : ℕ) : ExtendsWord (N n).word z := by
      induction n with
      | zero => intro i; exact Fin.elim0 i
      | succ n ih =>
        rw [hStep n]
        change ExtendsWord (Fin.snoc (N n).word (z n)) z
        exact extendsWord_snoc ih
    have hPt (n : ℕ) : (H∩(N (n+1)).region).Nonempty := by
      rw [hStep n]
      have h : p∈(N (n+1)).region := ha (n+1)
      rw [hStep n] at h
      exact (N n).child_has_member_H (k n) h
    choose x hx using hPt
    have hxNear (n : ℕ) : x n∈prefixNeighborhood p (n+1) := by
      have hpNext : p∈(N (n+1)).region := ha (n+1)
      have hxNext : x n∈(N (n+1)).region := (hx n).2
      rw [hStep n] at hpNext hxNext
      exact (N n).child_same_prefix (k n) hpNext hxNext
    have hxLim : Tendsto x atTop (𝓝 p) :=
      tendsto_of_mem_prefixNeighborhood (fun n i hi => hxNear n i (Nat.lt_succ_of_lt hi))
    have hCode (n : ℕ) : ∃ w, ExtendsWord (N (n+1)).word w ∧
        x n∈decodeCompactHit (Φ w) := by
      obtain ⟨hxH,O,_,hxO,hDom⟩ := (N (n+1)).good (hx n)
      obtain ⟨w,hExt,hW⟩ := hDom {x n} isCompact_singleton (singleton_subset_iff.2 ⟨hxH,hxO⟩)
      exact ⟨w,hExt,hW (mem_singleton _)⟩
    choose w hw hIn using hCode
    have hwLim : Tendsto w atTop (𝓝 z) := by
      apply tendsto_pi_nhds.2
      intro j
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop j] with n hj
      let i : Fin (n+1) := ⟨j,Nat.lt_succ_of_le hj⟩
      exact (hWord (n+1) i).trans (hw n i).symm
    have hpInc : (Φ z,p)∈{q : CompactHitCode×Cantor | q.2∈decodeCompactHit q.1} :=
      isClosed_decodeCompactHit_membership.mem_of_tendsto
        (((hCont.tendsto z).comp hwLim).prodMk_nhds hxLim) (Eventually.of_forall hIn)
    have hz : Φ z∈compactCodesOf H := hΦ ▸ mem_range_self z
    obtain ⟨F,⟨hF,hFH⟩,hRead⟩ := hz
    have hpF : p∈decodeCompactHit (Φ z) := hpInc
    rw [← hRead,decodeCompactHit_compactHitCode hF.isClosed] at hpF
    exact hFH hpF
  · exact fun _ hp => mem_iInter.2 fun n => subset_prefixLevel hΦ n hp

theorem christensen_actual_H_GDelta (hΦ : range Φ=compactCodesOf H) (hCont : Continuous Φ) :
    IsGδ H := by
  rw [← iInter_prefixLevel_eq hΦ hCont]
  exact IsGδ.iInter_of_isOpen (isOpen_prefixLevel hΦ)

theorem christensen_actual_P_compact_sequence {N : Type u} {I : PrintedIdeal N}
    (R : CantorRepresentation I) {Ψ : BaireCode→CompactHitCode}
    (hΨ : range Ψ=compactCodesOf R.H) (hCont : Continuous Ψ) :
    ∃ F : ℕ→Set Cantor, (∀ n,IsCompact (F n) ∧ F n⊆R.P) ∧ (⋃ n,F n)=R.P := by
  classical
  let K := accumulation R.e univ
  let F (n : ℕ) := K ∩ (prefixLevel hΨ n)ᶜ
  have hChar (p : Cantor) : p∈R.P ↔ p∈K ∧ p∉R.H := by
    constructor
    · intro hP
      exact ⟨show p∈accumulation R.e univ from R.full ▸ (show p∈R.H∪R.P from Or.inr hP),
        fun hH => Set.disjoint_left.1 R.disjoint hH hP⟩
    · intro hp
      have hHP : p∈R.H∪R.P := R.full.symm ▸ hp.1
      exact hHP.resolve_left hp.2
  refine ⟨F,?_,?_⟩
  · intro n
    exact ⟨((accumulationSet_isClosed _).inter
      (isOpen_prefixLevel hΨ n).isClosed_compl).isCompact,
      fun p hp => (hChar p).2 ⟨hp.1,fun hH => hp.2 (subset_prefixLevel hΨ n hH)⟩⟩
  · ext p
    constructor
    · intro hp
      obtain ⟨n,hn⟩ := mem_iUnion.1 hp
      exact (hChar p).2 ⟨hn.1,fun hH => hn.2 (subset_prefixLevel hΨ n hH)⟩
    · intro hp
      obtain ⟨hpK,hpH⟩ := (hChar p).1 hp
      have hOut : p∉⋂ n,prefixLevel hΨ n := fun h => hpH (iInter_prefixLevel_eq hΨ hCont ▸ h)
      have hSome : ∃ n,p∉prefixLevel hΨ n := by
        by_contra hn
        exact hOut (mem_iInter.2 fun n => not_not.1 (fun h => hn ⟨n,h⟩))
      obtain ⟨n,hn⟩ := hSome
      exact mem_iUnion.2 ⟨n,⟨hpK,hn⟩⟩

#print axioms christensen_actual_H_GDelta
#print axioms christensen_actual_P_compact_sequence

end InvariantsUniversality.Return.CountableSeparation
