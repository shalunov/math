import IUClosedBankCategoryStock
import Mathlib.Order.Zorn

namespace InvariantsUniversality.MarkedFreeze.TailTurbulence
open Set Filter Function Topology TopologicalSpace
open scoped Classical Topology
noncomputable section
universe u v

variable {X : Type u} [TopologicalSpace X]

theorem disjoint_dense_labelled_refinement {A : Type v} (r : A→Set X) (A₀ : Set A)
    {P : Set X} (hNon : ∀ a∈A₀,(r a).Nonempty)
    (hLocal : ∀ (U : Set X),IsOpen U→U.Nonempty→U⊆P→∃ a∈A₀,r a⊆U) :
    ∃ T : Set A,T⊆A₀ ∧ T.PairwiseDisjoint r ∧
      ∀ (U : Set X),IsOpen U→U.Nonempty→U⊆P→(U∩⋃ a : T,r a.val).Nonempty := by
  let B : Set (Set A) := {b | b⊆A₀ ∧ b.PairwiseDisjoint r}
  obtain ⟨T,hT⟩ : ∃ T,Maximal (·∈B) T := by
    refine zorn_subset B (fun c hc hh=>⟨⋃₀ c,?_ ,fun _ h=>subset_sUnion_of_mem h⟩)
    exact ⟨sUnion_subset (fun b hb=>(hc hb).1),(pairwiseDisjoint_sUnion hh.directedOn).mpr
      (fun b hb=>(hc hb).2)⟩
  refine ⟨T,hT.prop.1,hT.prop.2,?_⟩
  intro U oU nU hU
  by_contra h
  obtain ⟨a,ha,haU⟩ := hLocal U oU nU hU
  have aDis (b : A) (hb : b∈T) : Disjoint (r a) (r b) := by
    rw [Set.disjoint_left]
    exact fun x hx hy=>h ⟨x,haU hx,mem_iUnion.mpr ⟨⟨b,hb⟩,hy⟩⟩
  have haT : a∉T := fun haT=>(hNon a ha).ne_empty (disjoint_self.mp (aDis a haT))
  exact haT (hT.mem_of_prop_insert
    ⟨insert_subset_iff.mpr ⟨ha,hT.prop.1⟩,hT.prop.2.insert_of_notMem haT aDis⟩)

theorem nonmeagre_compatible_labelled_paths [BaireSpace X]
    (A : ℕ→Type v) (r : ∀ n,A n→Set X) (E : ∀ n,A n→A (n+1)→Prop)
    (oR : ∀ n a,IsOpen (r n a)) (nR : ∀ n a,(r n a).Nonempty)
    (hLocal : ∀ n (a : A n) (U : Set X),IsOpen U→U.Nonempty→U⊆r n a→
      ∃ b : A (n+1),E n a b ∧ r (n+1) b⊆U) (a₀ : A 0) :
    ∃ Q : Set X,¬IsMeagre Q ∧ ∀ x∈Q,
      ∃ a : (n : ℕ)→A n,a 0=a₀ ∧ (∀ n,x∈r n (a n)) ∧ ∀ n,E n (a n) (a (n+1)) := by
  have hCh (n : ℕ) (a : A n) : ∃ T : Set (A (n+1)),
      (∀ b∈T,E n a b ∧ r (n+1) b⊆r n a) ∧ T.PairwiseDisjoint (r (n+1)) ∧
      ∀ (U : Set X),IsOpen U→U.Nonempty→U⊆r n a→(U∩⋃ b : T,r (n+1) b.val).Nonempty := by
    exact disjoint_dense_labelled_refinement (r (n+1)) {b | E n a b ∧ r (n+1) b⊆r n a}
      (fun b _=>nR _ b) (fun U oU nU hU=>by
        obtain ⟨b,hb,hbU⟩ := hLocal n a U oU nU hU
        exact ⟨b,⟨hb,hbU.trans hU⟩,hbU⟩)
  choose child hC disjC dC using hCh
  let S : (n : ℕ)→Set (A n) :=
    Nat.rec (motive:=fun n=>Set (A n)) {a₀} (fun n s=>⋃ a : s,child n a.val)
  let D (n : ℕ) : Set X := ⋃ a : S n,r n a.val
  have oD (n : ℕ) : IsOpen (D n) := isOpen_iUnion (fun a=>oR n a.val)
  have disjD (n : ℕ) : (S n).PairwiseDisjoint (r n) := by
    induction n with
    | zero=>exact subsingleton_singleton.pairwise _
    | succ n ih =>
      intro b hb c hc hbc
      obtain ⟨p,hp⟩ := mem_iUnion.mp hb
      obtain ⟨q,hq⟩ := mem_iUnion.mp hc
      by_cases h : p.val=q.val
      · exact disjC n p.val hp (h.symm ▸ hq) hbc
      · exact (ih p.property q.property h).mono (hC n p.val b hp).2 (hC n q.val c hq).2
  have dD (n : ℕ) (U : Set X) (oU : IsOpen U) (nU : U.Nonempty) (hU : U⊆r 0 a₀) :
      (U∩D n).Nonempty := by
    induction n with
    | zero =>
      obtain ⟨x,hx⟩ := nU
      exact ⟨x,hx,mem_iUnion.mpr ⟨⟨a₀,rfl⟩,hU hx⟩⟩
    | succ n ih =>
      obtain ⟨x,hxU,hxD⟩ := ih
      obtain ⟨p,hp⟩ := mem_iUnion.mp hxD
      obtain ⟨y,hy,hChild⟩ := dC n p.val (U∩r n p.val) (oU.inter (oR n p.val))
        ⟨x,hxU,hp⟩ inter_subset_right
      obtain ⟨b,hb⟩ := mem_iUnion.mp hChild
      have hSb : b.val∈S (n+1) := mem_iUnion.mpr ⟨p,b.property⟩
      exact ⟨y,hy.1,mem_iUnion.mpr ⟨⟨b.val,hSb⟩,hb⟩⟩
  let U (n : ℕ) := D n ∪ (closure (r 0 a₀))ᶜ
  have oU (n : ℕ) : IsOpen (U n) := (oD n).union isClosed_closure.isOpen_compl
  have dU (n : ℕ) : Dense (U n) := by
    apply dense_iff_inter_open.mpr
    intro W oW nW
    by_cases h : (W∩r 0 a₀).Nonempty
    · obtain ⟨y,hy,hD⟩ := dD n (W∩r 0 a₀) (oW.inter (oR 0 a₀)) h inter_subset_right
      exact ⟨y,hy.1,Or.inl hD⟩
    · obtain ⟨x,hx⟩ := nW
      exact ⟨x,hx,Or.inr (fun e=>h ((mem_closure_iff.mp e) W oW hx))⟩
  let Q := (r 0 a₀)∩⋂ n,U n
  have rAll : (⋂ n,U n)∈residual X := residual_of_dense_Gδ
    (IsGδ.iInter_of_isOpen oU) (dense_iInter_of_isOpen_nat oU dU)
  have nQ : ¬IsMeagre Q := by
    intro h
    obtain ⟨x,hx,hAll,hNot⟩ := (dense_of_mem_residual (inter_mem rAll h)).inter_open_nonempty
      (r 0 a₀) (oR 0 a₀) (nR 0 a₀)
    exact hNot ⟨hx,hAll⟩
  refine ⟨Q,nQ,fun x hx=>?_⟩
  have hWitness (n : ℕ) : ∃ a : S n,x∈r n a.val := by
    have hn := mem_iInter.mp hx.2 n
    exact mem_iUnion.mp (hn.elim id (fun hn=>False.elim (hn (subset_closure hx.1))))
  choose a ha using hWitness
  refine ⟨fun n=>(a n).val,(a 0).property,ha,?_⟩
  intro n
  obtain ⟨p,hp⟩ := mem_iUnion.mp (a (n+1)).property
  have hParent : x∈r n p.val := (hC n p.val _ hp).2 (ha (n+1))
  have he : p.val=(a n).val := by
    by_contra h
    exact disjoint_left.mp (disjD n p.property (a n).property h) hParent (ha n)
  change E n (a n).val (a (n+1)).val
  rw [←he]
  exact (hC n p.val _ hp).1

end
end InvariantsUniversality.MarkedFreeze.TailTurbulence

#print axioms InvariantsUniversality.MarkedFreeze.TailTurbulence.nonmeagre_compatible_labelled_paths
