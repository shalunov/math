import IUCantorHaarPrefixDifferentiationStock

namespace InvariantsUniversality.Chapter4.Eggleston
open Set Filter Topology MeasureTheory MeasurableSpace ProbabilityTheory Function
open JPCube (fairHaar)
open scoped Classical Topology ProbabilityTheory ENNReal
noncomputable section

abbrev CantorNode := Σ n, BinaryWord n

def cantorNode (x : Cantor) (n : ℕ) : CantorNode :=
  ⟨n, cantorPrefix n x⟩

def CantorTreeBody (T : Set CantorNode) : Set Cantor :=
  {x | ∀ n, cantorNode x n ∈ T}

def CantorSplittingTree (T : Set CantorNode) : Prop :=
  T.Nonempty ∧
  (∀ (s : CantorNode), s∈T → ∀ n (hn : n≤s.1),
    (⟨n, fun i => s.2 ⟨i.val, i.isLt.trans_le hn⟩⟩ : CantorNode) ∈ T) ∧
  ∀ (s : CantorNode), s∈T → ∃ N : ℕ, ∀ k ≥ N, ∀ b : Bool,
    ∃ x ∈ CantorTreeBody T, cantorNode x s.1=s ∧ x k=b

def cantorPrefixTree (K : Set Cantor) : Set CantorNode :=
  {s | ∃ x∈K, cantorNode x s.1=s}

theorem cantorCylinder_eq_of_mem {a x : Cantor} {n : ℕ}
    (h : x ∈ PiNat.cylinder a n) : PiNat.cylinder x n = PiNat.cylinder a n := by
  ext y
  rw [PiNat.mem_cylinder_iff,PiNat.mem_cylinder_iff]
  have h' := PiNat.mem_cylinder_iff.mp h
  exact ⟨fun hy i hi => (hy i hi).trans (h' i hi),
    fun hy i hi => (hy i hi).trans (h' i hi).symm⟩

theorem cantorCylinder_closed (a : Cantor) (n : ℕ) :
    IsClosed (PiNat.cylinder a n) := by
  rw [PiNat.cylinder_eq_pi]
  exact isClosed_set_pi fun _ _ => isClosed_singleton

theorem cantorCylinder_subset_open {U : Set Cantor} (hU : IsOpen U) {x : Cantor} (hx : x∈U) :
    ∃ n, PiNat.cylinder x n ⊆ U := by
  obtain ⟨W,⟨a,n,rfl⟩,hxW,hWU⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _=>Bool)).exists_subset_of_mem_open hx hU
  exact ⟨n,cantorCylinder_eq_of_mem hxW ▸ hWU⟩

theorem cantorPrefixTree_body {K : Set Cantor} (hK : IsClosed K) :
    CantorTreeBody (cantorPrefixTree K) = K := by
  ext x
  constructor
  · intro hx
    by_contra hxK
    obtain ⟨n,hn⟩ := cantorCylinder_subset_open hK.isOpen_compl (x:=x) hxK
    obtain ⟨y,hy,hEq⟩ := hx n
    have hxy : cantorPrefix n y=cantorPrefix n x := by
      simpa [cantorNode] using hEq
    exact (hn (PiNat.mem_cylinder_iff.mpr fun i hi => congrFun hxy ⟨i,hi⟩)) hy
  · intro hx n
    exact ⟨x,hx,rfl⟩

structure CantorFusion where
  anchors : ℕ → Finset Cantor
  nonempty : (anchors 0).Nonempty
  width : ℕ → ℕ
  grows : ∀ n, n≤width n
  permanent : ∀ n, anchors n ⊆ anchors (n+1)
  descent : ∀ n x, x∈anchors (n+1) →
    ∃ a∈anchors n, x∈PiNat.cylinder a (width n)
  split : ∀ n a, a∈anchors n → ∀ k≥width n, ∀ b : Bool,
    ∃ x∈anchors (n+1), x∈PiNat.cylinder a (width n) ∧ x k=b

namespace CantorFusion

def stage (F : CantorFusion) (n : ℕ) : Set Cantor :=
  ⋃ a ∈ F.anchors n, PiNat.cylinder a (F.width n)

def limit (F : CantorFusion) : Set Cantor := ⋂ n, F.stage n

theorem stage_closed (F : CantorFusion) (n : ℕ) : IsClosed (F.stage n) :=
  isClosed_biUnion_finset fun a _ => cantorCylinder_closed a _

theorem limit_closed (F : CantorFusion) : IsClosed F.limit :=
  isClosed_iInter F.stage_closed

theorem limit_compact (F : CantorFusion) : IsCompact F.limit :=
  F.limit_closed.isCompact

theorem mem_stage {F : CantorFusion} {n : ℕ} {x : Cantor} :
    x∈F.stage n ↔ ∃ a∈F.anchors n, x∈PiNat.cylinder a (F.width n) := by
  simp [stage]

theorem stage_decreasing (F : CantorFusion) (hW : Monotone F.width) :
    Antitone F.stage := by
  apply antitone_nat_of_succ_le
  intro n x hx
  obtain ⟨a,ha,hxa⟩ := mem_stage.mp hx
  obtain ⟨b,hb,hab⟩ := F.descent n a ha
  refine mem_stage.mpr ⟨b,hb,?_⟩
  rw [← cantorCylinder_eq_of_mem hab]
  exact PiNat.cylinder_anti a (hW (Nat.le_succ n)) hxa

theorem anchors_perm (F : CantorFusion) : Monotone F.anchors :=
  monotone_nat_of_le_succ F.permanent

theorem anchor_mem_limit (F : CantorFusion) (hW : Monotone F.width) {n : ℕ} {a : Cantor}
    (ha : a∈F.anchors n) : a∈F.limit := by
  refine mem_iInter.mpr fun j => ?_
  rcases le_total j n with hj|hj
  · exact F.stage_decreasing hW hj (mem_stage.mpr ⟨a,ha,PiNat.self_mem_cylinder _ _⟩)
  · exact mem_stage.mpr ⟨a,F.anchors_perm hj ha,PiNat.self_mem_cylinder _ _⟩

theorem limit_nonempty (F : CantorFusion) (hW : Monotone F.width) : F.limit.Nonempty :=
  let ⟨x,hx⟩ := F.nonempty; ⟨x,F.anchor_mem_limit hW hx⟩

def chooseAnchor (F : CantorFusion) {x : Cantor} (hx : x∈F.limit) (n : ℕ) : Cantor :=
  (mem_stage.mp (mem_iInter.mp hx n)).choose

theorem chooseAnchor_mem (F : CantorFusion) {x : Cantor} (hx : x∈F.limit) (n : ℕ) :
    F.chooseAnchor hx n∈F.anchors n :=
  (mem_stage.mp (mem_iInter.mp hx n)).choose_spec.1

theorem mem_chooseAnchor_cylinder (F : CantorFusion) {x : Cantor} (hx : x∈F.limit) (n : ℕ) :
    x∈PiNat.cylinder (F.chooseAnchor hx n) (F.width n) :=
  (mem_stage.mp (mem_iInter.mp hx n)).choose_spec.2

theorem chooseAnchor_tendsto (F : CantorFusion) {x : Cantor} (hx : x∈F.limit) :
    Tendsto (F.chooseAnchor hx) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro k
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (k+1)] with n hn
  exact (PiNat.mem_cylinder_iff.mp (F.mem_chooseAnchor_cylinder hx n) k
    (lt_of_lt_of_le (Nat.lt_succ_self k) (hn.trans (F.grows n))))

theorem chooseAnchor_descent (F : CantorFusion) (hW : Monotone F.width)
    {x : Cantor} (hx : x∈F.limit) (n : ℕ) :
    F.chooseAnchor hx (n+1) ∈ PiNat.cylinder (F.chooseAnchor hx n) (F.width n) := by
  rw [← cantorCylinder_eq_of_mem (F.mem_chooseAnchor_cylinder hx n)]
  exact (PiNat.mem_cylinder_comm _ _ _).mp
    (PiNat.cylinder_anti _ (hW (Nat.le_succ n)) (F.mem_chooseAnchor_cylinder hx (n+1)))

theorem chooseAnchor_ne_of_coordinate (F : CantorFusion) {x y : Cantor}
    (hx : x∈F.limit) (hy : y∈F.limit) (k : ℕ) (hxy : x k≠y k) {n : ℕ}
    (hn : k<F.width n) : F.chooseAnchor hx n ≠ F.chooseAnchor hy n := by
  intro hh
  apply hxy
  exact (PiNat.mem_cylinder_iff.mp (F.mem_chooseAnchor_cylinder hx n) k hn).trans
    ((congrFun hh k).trans
      (PiNat.mem_cylinder_iff.mp (F.mem_chooseAnchor_cylinder hy n) k hn).symm)

theorem limit_prefixTree_splits (F : CantorFusion) (hW : Monotone F.width) :
    CantorSplittingTree (cantorPrefixTree F.limit) := by
  have hB := cantorPrefixTree_body F.limit_closed
  obtain ⟨a,ha⟩ := F.limit_nonempty hW
  refine ⟨⟨cantorNode a 0,a,ha,rfl⟩,?_,?_⟩
  · intro s hs n hn
    obtain ⟨x,hx,hxEq⟩ := hs
    refine ⟨x,hx,?_⟩
    cases s with
    | mk m w =>
      have hw : cantorPrefix m x=w := by simpa [cantorNode] using hxEq
      subst w
      rfl
  · intro s hs
    obtain ⟨x,hx,hEq⟩ := hs
    let n := s.1
    refine ⟨F.width n,fun k hk b => ?_⟩
    obtain ⟨y,hy,hyC,hyB⟩ := F.split n (F.chooseAnchor hx n)
      (F.chooseAnchor_mem hx n) k hk b
    refine ⟨y,hB.symm ▸ F.anchor_mem_limit hW hy,?_,hyB⟩
    rw [← hEq]
    have hyX : y ∈ PiNat.cylinder x n := by
      rw [← cantorCylinder_eq_of_mem (F.mem_chooseAnchor_cylinder hx n)] at hyC
      exact PiNat.cylinder_anti x (F.grows n) hyC
    exact congrArg (fun c : BinaryWord n => (Sigma.mk n c : CantorNode))
      (funext fun i => PiNat.mem_cylinder_iff.mp hyX i i.isLt)

end CantorFusion

#print axioms cantorPrefixTree_body
#print axioms CantorFusion.limit_prefixTree_splits
#print axioms CantorFusion.chooseAnchor_tendsto

end
end InvariantsUniversality.Chapter4.Eggleston
