import IUTSIClosedTestTransferStock
import IUMarkedExhaustionPi03Stock

namespace InvariantsUniversality.NonarchimedeanTSI
open Set Function Filter Topology TopologicalSpace
open MarkedFreeze.ExhaustionRoster (IsPi03)
open scoped Classical Topology
noncomputable section
universe u v w
variable {G : Type u} [Group G] [TopologicalSpace G] [BaireSpace G]
variable {X : Type v} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

abbrev FiberIndex (B : QuotientChartBasis.{u,w} G) := Σ n,B.K n

def fiberAt (B : QuotientChartBasis.{u,w} G) (a : FiberIndex B) : Set G :=
  cosetFiber (B.q a.1) a.2

def forcingClosed (B : QuotientChartBasis.{u,w} G) (F : Set X) (a : FiberIndex B) : Set X :=
  {x | ∀ g∈fiberAt B a,g • x∈F}

omit [BaireSpace G] in
theorem forcingClosed_isClosed (B : QuotientChartBasis.{u,w} G) {F : Set X}
    (hF : IsClosed F) (a : FiberIndex B) : IsClosed (forcingClosed B F a) := by
  rw [show forcingClosed B F a = ⋂ g : fiberAt B a,(fun x : X=>g.val • x) ⁻¹' F by
    ext x; simp only [forcingClosed,mem_ofPred_eq,mem_iInter,mem_preimage,Subtype.forall]]
  exact isClosed_iInter fun g=>hF.preimage (continuous_const.smul continuous_id)

omit [BaireSpace G] [ContinuousSMul G X] [TopologicalSpace X] in
theorem forcingClosed_coset_constant (B : QuotientChartBasis.{u,w} G) (F : Set X)
    (a : FiberIndex B) (x : X) {g h : G} (he : B.q a.1 g=B.q a.1 h) :
    g • x∈forcingClosed B F a ↔ h • x∈forcingClosed B F a := by
  have aux (g h : G) (he : B.q a.1 g=B.q a.1 h)
      (hg : g • x∈forcingClosed B F a) : h • x∈forcingClosed B F a := by
    intro k hk
    have hr : k*h*g⁻¹∈fiberAt B a := by
      change B.q a.1 k=a.2 at hk
      change B.q a.1 (k*h*g⁻¹)=a.2
      rw [map_mul,map_mul,map_inv,he,hk,mul_inv_cancel_right]
    simpa only [←mul_smul,inv_mul_cancel_right] using hg (k*h*g⁻¹) hr
  exact ⟨aux g h he,aux h g he.symm⟩

omit [BaireSpace G] [ContinuousSMul G X] [TopologicalSpace X] in
theorem forcingClosed_action_preimage_clopen (B : QuotientChartBasis.{u,w} G) (F : Set X)
    (a : FiberIndex B) (x : X) :
    IsClopen {g : G | g • x∈forcingClosed B F a} := by
  have hm (b : Set G) (hb : ∀ g h,B.q a.1 g=B.q a.1 h→(g∈b ↔ h∈b)) : IsOpen b := by
    apply isOpen_iff_mem_nhds.mpr
    intro g hg
    have hS : cosetFiber (B.q a.1) (B.q a.1 g)⊆b :=
      fun _ hk=>(hb _ _ hk.symm).mp hg
    exact mem_of_superset ((B.openFiber a.1 (B.q a.1 g)).mem_nhds rfl) hS
  let S : Set G := {g | g • x∈forcingClosed B F a}
  have hC := (hm Sᶜ (fun g h he=>not_congr (forcingClosed_coset_constant B F a x he))).isClosed_compl
  exact ⟨by simpa only [compl_compl] using hC,
    hm S (fun g h he=>forcingClosed_coset_constant B F a x he)⟩

omit [BaireSpace G] [ContinuousSMul G X] in
theorem fiberAt_clopen (B : QuotientChartBasis.{u,w} G) (a : FiberIndex B) : IsClopen (fiberAt B a) := by
  refine ⟨?_,B.openFiber a.1 a.2⟩
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro g hg
  exact mem_of_superset ((B.openFiber a.1 (B.q a.1 g)).mem_nhds rfl)
    (fun h hh he=>hg (show B.q a.1 g=a.2 from hh.symm.trans he))

theorem invariant_pi03_coset_exact (B : QuotientChartBasis.{u,w} G)
    {A : Set X} (F : ℕ→ℕ→Set X) (hF : ∀ m j,IsClosed (F m j))
    (hA : A=⋂ m,⋃ j,F m j) (hInv : ∀ (g : G) (z : X),g • z∈A ↔ z∈A) (x : X) :
    x∈A ↔ ∀ (m : ℕ) (a : FiberIndex B),
      ∃ (j : ℕ) (b : FiberIndex B),fiberAt B b⊆fiberAt B a ∧ x∈forcingClosed B (F m j) b := by
  constructor
  · intro hx m a
    let E (j : ℕ) : Set G := {g | g • x∈F m j}∩fiberAt B a
    have he : ∀ (g : G),g∈fiberAt B a→∃ j,g∈E j := by
      intro g hg
      have h := (hInv g x).mpr hx
      rw [hA] at h
      obtain ⟨j,hj⟩ := mem_iUnion.mp (mem_iInter.mp h m)
      exact ⟨j,hj,hg⟩
    have hn : ∃ j,¬IsMeagre (E j) := by
      by_contra! hm
      obtain ⟨g,hg⟩ := B.surj a.1 a.2
      apply not_isMeagre_of_isOpen (B.openFiber a.1 a.2) ⟨g,hg⟩
      exact (isMeagre_iUnion hm).mono fun g hg=>mem_iUnion.mpr (he g hg)
    obtain ⟨j,hj⟩ := hn
    have hc : IsClosed (E j) :=
      ((hF m j).preimage (continuous_id.smul continuous_const)).inter (fiberAt_clopen B a).1
    have hi : (interior (E j)).Nonempty := by
      by_contra! h
      have hh : IsNowhereDense (E j) := by rwa [IsNowhereDense,hc.closure_eq]
      exact hj hh.isMeagre
    obtain ⟨g,hg⟩ := hi
    obtain ⟨n,hn⟩ := B.basis (interior (E j)) isOpen_interior g hg
    let b : FiberIndex B := ⟨n,B.q n g⟩
    have hsub : fiberAt B b⊆E j := hn.trans interior_subset
    exact ⟨j,b,fun _ hk=>(hsub hk).2,fun _ hk=>(hsub hk).1⟩
  · intro h
    let V (m : ℕ) : Set G := ⋃ j,interior {g : G | g • x∈F m j}
    have ho (m : ℕ) : IsOpen (V m) := isOpen_iUnion fun _=>isOpen_interior
    have hd (m : ℕ) : Dense (V m) := by
      apply dense_iff_inter_open.mpr
      intro W hW hne
      obtain ⟨g,hg⟩ := hne
      obtain ⟨n,hn⟩ := B.basis W hW g hg
      obtain ⟨j,b,hb,hx⟩ := h m ⟨n,B.q n g⟩
      obtain ⟨k,hk⟩ := B.surj b.1 b.2
      have hb' : fiberAt B b⊆interior {k : G | k • x∈F m j} :=
        interior_maximal hx (B.openFiber b.1 b.2)
      exact ⟨k,hn (hb hk),mem_iUnion.mpr ⟨j,hb' hk⟩⟩
    obtain ⟨g,hg⟩ := (dense_iInter_of_isOpen_nat ho hd).nonempty
    apply (hInv g x).mp
    rw [hA]
    apply mem_iInter.mpr
    intro m
    obtain ⟨j,hj⟩ := mem_iUnion.mp (mem_iInter.mp hg m)
    exact mem_iUnion.mpr ⟨j,(interior_subset : interior {g : G | g • x∈F m j} ⊆ _) hj⟩

end
end InvariantsUniversality.NonarchimedeanTSI

#print axioms InvariantsUniversality.NonarchimedeanTSI.invariant_pi03_coset_exact
