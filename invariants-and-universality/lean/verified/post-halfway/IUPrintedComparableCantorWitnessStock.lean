import IUPrintedErasureImageForkStock
import TauKU

universe u v
namespace InvariantsUniversality.Chapter4.Interval.ErasureReflection
open Set Function MeasureTheory Filter Topology TopologicalSpace
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3200000

abbrev RealTape := ℕ→Bool

/-- A concrete continuous choice of witnesses through the previously
verified disjoint-image cylinder fork. -/
def imageForkWitness (W : ImageForkCode) (x : RealTape) (k : ℕ) : ℕ :=
  W.2 (binaryTape x (k+1)) k

theorem imageForkWitness_continuous (W : ImageForkCode) : Continuous (imageForkWitness W) := by
  apply continuous_pi
  intro k
  rw [continuous_iff_continuousAt]
  intro x
  have h (i : ℕ) : ∀ᶠ y : RealTape in 𝓝 x,y i=x i :=
    (continuous_apply i).continuousAt ((isOpen_discrete _).mem_nhds (mem_singleton _))
  have hF : ∀ᶠ y : RealTape in 𝓝 x,∀ i∈Finset.range (k+1),y i=x i :=
    (Finset.range (k+1)).eventually_all.mpr (fun i _=>h i)
  refine continuousAt_const.congr (show (fun y : RealTape=>imageForkWitness W y k)
      =ᶠ[𝓝 x] fun _=>imageForkWitness W x k from ?_).symm
  filter_upwards [hF] with y hy
  unfold imageForkWitness
  rw [binaryTape_eq (fun i hi=>hy i (Finset.mem_range.mpr hi))]

theorem imageForkWitness_mem {Z : Type v} {g : BaireCode→Z} {W : ImageForkCode}
    (h : goodImageFork (fun _=>()) g () W) (x : RealTape) (n : ℕ) :
    imageForkWitness W x∈cylinder (W.1 (binaryTape x n)) := by
  have nested {i j : ℕ} (hij : i≤j) :
      cylinder (W.1 (binaryTape x j))⊆cylinder (W.1 (binaryTape x i)) := by
    induction j,hij using Nat.le_induction with
    | base => exact subset_rfl
    | succ j _ ih => exact (h.2.1 (binaryTape x j) (x j)).trans ih
  have conv : Tendsto (fun n=>W.2 (binaryTape x n)) atTop (𝓝 (imageForkWitness W x)) := by
    apply tendsto_pi_nhds.mpr
    intro k
    have hL := (h.1 (binaryTape x (k+1))).2.2
    rw [binaryTape_length] at hL
    have e : (fun n=>W.2 (binaryTape x n) k)=ᶠ[atTop] fun _=>imageForkWitness W x k :=
      (eventually_ge_atTop (k+1)).mono (fun n hn=>
        common_cylinder_agree ((nested hn) (h.1 (binaryTape x n)).1)
          (h.1 (binaryTape x (k+1))).1 k ((Nat.lt_succ_self k).trans_le hL))
    exact (tendsto_congr' e).mpr tendsto_const_nhds
  exact (cylinder_closed _).mem_of_tendsto conv
    ((eventually_ge_atTop n).mono (fun m hm=>(nested hm) (h.1 (binaryTape x m)).1))

theorem continuous_injective_image_witness {Z : Type v} [TopologicalSpace Z] [T2Space Z]
    (g : BaireCode→Z) (hg : Continuous g) (h : ¬(range g).Countable) :
    ∃ j : RealTape→BaireCode,Continuous j ∧ Injective (g ∘ j) := by
  have h' : ¬(g '' {p : BaireCode | (fun _ : BaireCode=>()) p=()}).Countable := by
    simpa using h
  obtain ⟨W,hW⟩ := goodImageFork_exists (fun _=>()) g hg () h'
  refine ⟨imageForkWitness W,imageForkWitness_continuous W,?_⟩
  intro x y e
  by_contra hn
  have hen : ∃ n,x n≠y n := by
    by_contra! he
    exact hn (funext he)
  let n := Nat.find hen
  have hd := Nat.find_spec hen
  have he : binaryTape x n=binaryTape y n :=
    binaryTape_eq (fun i hi=>not_not.mp (Nat.find_min hen hi))
  have hx : g (imageForkWitness W x)∈g '' cylinder (W.1 (x n::binaryTape x n)) :=
    ⟨_,imageForkWitness_mem hW x (n+1),rfl⟩
  have hy : g (imageForkWitness W y)∈g '' cylinder (W.1 (y n::binaryTape x n)) :=
    ⟨_,he.symm ▸ imageForkWitness_mem hW y (n+1),rfl⟩
  change g (imageForkWitness W x)=g (imageForkWitness W y) at e
  cases ex : x n <;> cases ey : y n
  · exact hd (ex.trans ey.symm)
  · rw [ex] at hx
    rw [ey,←e] at hy
    exact Set.disjoint_left.mp (hW.2.2 _) hx hy
  · rw [ex,e] at hx
    rw [ey] at hy
    exact Set.disjoint_left.mp (hW.2.2 _) hy hx
  · exact hd (ex.trans ey.symm)

theorem singleton_realTape_meagre (x : RealTape) : IsMeagre ({x} : Set RealTape) := by
  have hd : Dense ({x} : Set RealTape)ᶜ := by
    rw [dense_iff_inter_open]
    intro U hU hN
    obtain ⟨y,hy⟩ := hN
    obtain ⟨F,V,hV,hSub⟩ := isOpen_pi_iff.mp hU y hy
    let n := F.sup id+1
    have hn : n∉F := by
      intro h
      have ht : n≤F.sup id := Finset.le_sup (f:=id) h
      exact (not_le_of_gt (Nat.lt_succ_self _)) ht
    let z (i : ℕ) := if i=n then !(x i) else y i
    have hz : z∈U := hSub fun i hi=>by simpa [z,show i≠n from (fun e=>hn (e ▸ hi))] using (hV i hi).2
    have zne : z≠x := by
      intro e
      have he := congrFun e n
      change (if n=n then !(x n) else y n)=x n at he
      cases h : x n <;> simp [h] at he
    exact ⟨z,hz,zne⟩
  exact residual_of_dense_open isClosed_singleton.isOpen_compl hd

theorem countable_realTape_meagre {A : Set RealTape} (hA : A.Countable) : IsMeagre A := by
  let : Countable A := hA.to_subtype
  have he : A=⋃ p : A, ({p.1} : Set RealTape) := Set.ext fun x=>by simp
  rw [he]
  exact isMeagre_iUnion fun p=>singleton_realTape_meagre p.1

end
end InvariantsUniversality.Chapter4.Interval.ErasureReflection

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureReflection.continuous_injective_image_witness
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureReflection.countable_realTape_meagre
