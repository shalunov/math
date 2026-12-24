import IUPrintedErasureCylinderStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval.ErasureReflection
open Set Function MeasureTheory Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3700000

abbrev WordCode := List Bool
abbrev ImageForkCode := (WordCode→List ℕ)×(WordCode→BaireCode)

def goodImageFork {Y : Type u} {Z : Type v} (f : BaireCode→Y) (g : BaireCode→Z)
    (y : Y) (W : ImageForkCode) : Prop :=
  (∀ l : WordCode, W.2 l∈cylinder (W.1 l) ∧ f (W.2 l)=y ∧ l.length≤(W.1 l).length) ∧
  (∀ l : WordCode,∀ b : Bool,cylinder (W.1 (b::l))⊆cylinder (W.1 l)) ∧
  ∀ l : WordCode,Disjoint (g '' cylinder (W.1 (false::l))) (g '' cylinder (W.1 (true::l)))

theorem not_countable_cantor : ¬Countable (ℕ→Bool) := by
  intro h
  let _ : Countable (ℕ→Bool) := h
  obtain ⟨f,hf⟩ := exists_surjective_nat (ℕ→Bool)
  let test (n : ℕ) : Bool := !(f n n)
  obtain ⟨j,hj⟩ := hf test
  have eq : f j j= !(f j j) := congrFun hj j
  cases E : f j j <;> simp [E] at eq

theorem goodImageFork_exists {Y : Type u} {Z : Type v}
    [TopologicalSpace Z] [T2Space Z] (f : BaireCode→Y) (g : BaireCode→Z)
    (hg : Continuous g) (y : Y)
    (hu : ¬(g '' {p | f p=y}).Countable) :
    ∃ W,goodImageFork f g y W := by
  have hn : ¬(seenIn f g y []).Countable := by simpa [seenIn,cylinder,tape] using hu
  obtain ⟨p,_,hp,_,hy,_,hR,_,_⟩ := choose_two_protected_distinct f g y [] hn
  let Node (n : ℕ) := {v : List ℕ×BaireCode //
    v.2∈cylinder v.1 ∧ f v.2=y ∧ g v.2∉rareImage f g y ∧ n≤v.1.length}
  have step (n : ℕ) (v : Node n) :
      ∃ w : Bool→Node (n+1),
        (∀ b,cylinder (w b).1.1⊆cylinder v.1.1) ∧
        Disjoint (g '' cylinder (w false).1.1) (g '' cylinder (w true).1.1) := by
    obtain ⟨c,q,h,dis⟩ := split_protected f g hg y v.1.1 (n+1)
      (protected_seen_uncountable f g y v.1.1 v.2.1 v.2.2.1 v.2.2.2.1)
    exact ⟨fun b=>⟨(c b,q b),(h b).1,(h b).2.1,(h b).2.2.1,(h b).2.2.2.2⟩,
      fun b=>(h b).2.2.2.1,dis⟩
  let root : Node 0 := ⟨([],p),hp,hy,hR,Nat.zero_le _⟩
  let fork (l : WordCode) : Node l.length :=
    List.rec (motive:=fun l=>Node l.length) root (fun b l w=>(step l.length w).choose b) l
  refine ⟨(fun l=>(fork l).1.1,fun l=>(fork l).1.2),?_⟩
  exact ⟨fun l=>⟨(fork l).2.1,(fork l).2.2.1,(fork l).2.2.2.2⟩,
    fun l b=>(step l.length (fork l)).choose_spec.1 b,
    fun l=>(step l.length (fork l)).choose_spec.2⟩

def binaryTape (x : ℕ→Bool) : ℕ→WordCode
  | 0 => []
  | n+1 => x n::binaryTape x n

@[simp] theorem binaryTape_length (x : ℕ→Bool) (n : ℕ) : (binaryTape x n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [binaryTape,List.length_cons,ih]

theorem binaryTape_eq {x y : ℕ→Bool} {n : ℕ} (h : ∀ i<n,x i=y i) :
    binaryTape x n=binaryTape y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [binaryTape,List.cons.injEq]
    exact ⟨h n (Nat.lt_succ_self n),ih (fun i hi=>h i (hi.trans (Nat.lt_succ_self n)))⟩

private theorem nested_imageFork {Y : Type u} {Z : Type v} {f : BaireCode→Y} {g : BaireCode→Z}
    {y : Y} {W : ImageForkCode} (h : goodImageFork f g y W) (x : ℕ→Bool)
    {m n : ℕ} (hm : m≤n) : cylinder (W.1 (binaryTape x n))⊆cylinder (W.1 (binaryTape x m)) := by
  induction n,hm using Nat.le_induction with
  | base => exact subset_rfl
  | succ n _ ih => exact (h.2.1 (binaryTape x n) (x n)).trans ih

private def branchPoint (W : ImageForkCode) (x : ℕ→Bool) (k : ℕ) : ℕ :=
  W.2 (binaryTape x (k+1)) k

private theorem branchPoint_tendsto {Y : Type u} {Z : Type v} {f : BaireCode→Y} {g : BaireCode→Z}
    {y : Y} {W : ImageForkCode} (h : goodImageFork f g y W) (x : ℕ→Bool) :
    Tendsto (fun n=>W.2 (binaryTape x n)) atTop (𝓝 (branchPoint W x)) := by
  apply tendsto_pi_nhds.mpr
  intro k
  have hL := (h.1 (binaryTape x (k+1))).2.2
  rw [binaryTape_length] at hL
  have e : (fun n=>W.2 (binaryTape x n) k)=ᶠ[atTop] fun _=>branchPoint W x k :=
    (eventually_ge_atTop (k+1)).mono (fun n hn=>
      common_cylinder_agree ((nested_imageFork h x hn) (h.1 (binaryTape x n)).1)
        (h.1 (binaryTape x (k+1))).1 k
        ((Nat.lt_succ_self k).trans_le hL))
  exact (tendsto_congr' e).mpr tendsto_const_nhds

theorem goodImageFork_uncountable {Y : Type u} {Z : Type v}
    [TopologicalSpace Y] [T2Space Y] {f : BaireCode→Y} (hf : Continuous f)
    {g : BaireCode→Z} {y : Y} {W : ImageForkCode} (h : goodImageFork f g y W) :
    ¬(g '' {p | f p=y}).Countable := by
  have branch_mem (x : ℕ→Bool) (n : ℕ) : branchPoint W x∈cylinder (W.1 (binaryTape x n)) :=
    (cylinder_closed _).mem_of_tendsto (branchPoint_tendsto h x)
      ((eventually_ge_atTop n).mono (fun m hm=>(nested_imageFork h x hm) (h.1 (binaryTape x m)).1))
  have branch_f (x : ℕ→Bool) : f (branchPoint W x)=y :=
    (isClosed_singleton.preimage hf).mem_of_tendsto (branchPoint_tendsto h x)
      (Eventually.of_forall (fun n=>(h.1 (binaryTape x n)).2.1))
  let mapped (x : ℕ→Bool) : g '' {p | f p=y} := ⟨g (branchPoint W x),⟨_,branch_f x,rfl⟩⟩
  have inj : Injective mapped := by
    intro x z eq
    by_contra hn
    have hen : ∃ i,x i≠z i := by
      by_contra! he
      exact hn (funext he)
    let n := Nat.find hen
    have hn : x n≠z n := Nat.find_spec hen
    have pre : binaryTape x n=binaryTape z n :=
      binaryTape_eq (fun i hi=>not_not.mp (Nat.find_min hen hi))
    have hx : g (branchPoint W x)∈g '' cylinder (W.1 (x n::binaryTape x n)) :=
      ⟨branchPoint W x,branch_mem x (n+1),rfl⟩
    have hz : g (branchPoint W z)∈g '' cylinder (W.1 (z n::binaryTape x n)) :=
      ⟨branchPoint W z,pre.symm ▸ branch_mem z (n+1),rfl⟩
    have ht : g (branchPoint W x)=g (branchPoint W z) := congrArg Subtype.val eq
    rcases hxB : x n <;> rcases hzB : z n
    · exact hn (hxB.trans hzB.symm)
    · rw [hxB] at hx
      rw [hzB,←ht] at hz
      exact Set.disjoint_left.mp (h.2.2 _) hx hz
    · rw [hxB,ht] at hx
      rw [hzB] at hz
      exact Set.disjoint_left.mp (h.2.2 _) hz hx
    · exact hn (hxB.trans hzB.symm)
  intro hC
  let _ : Countable (g '' {p | f p=y}) := hC.to_subtype
  exact not_countable_cantor inj.countable

end
end InvariantsUniversality.Chapter4.Interval.ErasureReflection

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureReflection.goodImageFork_exists
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureReflection.goodImageFork_uncountable
