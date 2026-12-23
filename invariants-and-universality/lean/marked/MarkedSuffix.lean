module
public import MarkedFinal
@[expose] public section
open Set Function Filter Topology TopologicalSpace
open scoped Topology
namespace InvariantsUniversality.MarkedSuffix
open JPCube

/-- Reindexing by any injection between coordinate types is an open
map on the complete product. The missing coordinates are filled
from the point witnessing membership in the original finite box. -/
theorem isOpenMap_precompose {I J X : Type*} [TopologicalSpace X]
    {f : I → J} (hf : Injective f) :
    IsOpenMap (fun x : J → X => x ∘ f) := by
  classical
  intro O hO
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨F,V,hV,hsub⟩ := isOpen_pi_iff.mp hO x hx
  let S := f ⁻¹' (F : Set J)
  have hS : S.Finite := (F.finite_toSet.preimage hf.injOn)
  let W := S.pi (fun i => V (f i))
  have hWo : IsOpen W := isOpen_set_pi hS (fun i hi => (hV _ hi).1)
  have hxW : x ∘ f ∈ W := fun i hi => (hV _ hi).2
  have hsub' : W ⊆ (fun x : J → X => x ∘ f) '' O := by
    intro y hy
    let z : J → X := fun j => if h : ∃ i, f i = j then y h.choose else x j
    have hz : z ∈ O := hsub (fun j hj => by
      by_cases h : ∃ i, f i = j
      · have hi : h.choose ∈ S := by change f h.choose ∈ (F : Set J); rw [h.choose_spec]; exact hj
        simpa only [z,dite_eq_left h,h.choose_spec] using hy h.choose hi
      · simpa only [z,dite_eq_right h] using (hV j hj).2)
    refine ⟨z,hz,funext fun i => ?_⟩
    have h : ∃ k, f k = f i := ⟨i,rfl⟩
    simp [z,h,hf h.choose_spec]
  exact mem_of_superset (hWo.mem_nhds hxW) hsub'

def readIndex {A : Type*} {n : ℕ} (w : Fin n ↪ A) (j : ℕ) : A ⊕ ℕ :=
  if h : j < n then Sum.inl (w ⟨j,h⟩) else Sum.inr (j-n)

theorem readIndex_injective {A : Type*} {n : ℕ} (w : Fin n ↪ A) : Injective (readIndex w) := by
  intro i j he
  by_cases hi : i < n <;> by_cases hj : j < n
  · have hw : (⟨i,hi⟩ : Fin n) = ⟨j,hj⟩ := w.injective (by simpa [readIndex,hi,hj] using he)
    exact congrArg Fin.val hw
  · simp [readIndex,hi,hj] at he
  · simp [readIndex,hi,hj] at he
  · have hn : i-n = j-n := by simpa [readIndex,hi,hj] using he
    omega

def readSuffix {A : Type*} {n : ℕ} (w : Fin n ↪ A) (x : A ⊕ ℕ → Cantor) : ℕ → Cantor :=
  x ∘ readIndex w

theorem continuous_readSuffix {A : Type*} {n : ℕ} (w : Fin n ↪ A) :
    Continuous (readSuffix w) :=
  continuous_pi fun i => continuous_apply (readIndex w i)

theorem isOpenMap_readSuffix {A : Type*} {n : ℕ} (w : Fin n ↪ A) :
    IsOpenMap (readSuffix w) := isOpenMap_precompose (readIndex_injective w)

theorem prefix_has_other (x : Cantor) (n : ℕ) :
    ∃ y ∈ PiNat.cylinder x n, y ≠ x := by
  let y := JPCube.flip {n} x
  refine ⟨y,PiNat.mem_cylinder_iff.mpr fun j hj => ?_,fun h => ?_⟩
  · simp [y,JPCube.flip,show j ≠ n by omega]
  · have he := congrFun h n
    cases hs : x n <;> simp [y,JPCube.flip,hs] at he

theorem dense_distinct_coords {I : Type*} {i j : I} (hne : i ≠ j) :
    Dense {x : I → Cantor | x i ≠ x j} := by
  classical
  refine dense_iff_inter_open.mpr fun U hU hneU => ?_
  obtain ⟨x,hx⟩ := hneU
  by_cases hh : x i ≠ x j
  · exact ⟨x,hx,hh⟩
  · obtain ⟨F,V,hV,hsub⟩ := isOpen_pi_iff.mp hU x hx
    let W := if i ∈ F then V i else univ
    have ho : IsOpen W := by by_cases h : i ∈ F <;> simp [W,h,(fun h => (hV i h).1)]
    have hi : x i ∈ W := by by_cases h : i ∈ F <;> simp [W,h,(fun h => (hV i h).2)]
    obtain ⟨n,_,hn⟩ := JPCube.exists_prefix ho hi 0
    obtain ⟨y,hy,hyne⟩ := prefix_has_other (x i) n
    let z : I → Cantor := fun k => if k = i then y else x k
    refine ⟨z,hsub (fun k hk => ?_),?_⟩
    · by_cases he : k = i
      · subst k
        have hik : i ∈ F := hk
        simpa [z,W,hik] using hn hy
      · simpa [z,he] using (hV k hk).2
    · change z i ≠ z j
      simpa only [z,ite_eq_left rfl,ite_eq_right hne.symm,show x j = x i from (not_not.mp hh).symm] using hyne

theorem dense_injective_array {I : Type*} [Countable I] :
    Dense {x : I → Cantor | Injective x} := by
  classical
  have ho (p : {p : I × I // p.1 ≠ p.2}) :
      IsOpen {x : I → Cantor | x p.val.1 ≠ x p.val.2} :=
    (isClosed_eq (continuous_apply p.val.1) (continuous_apply p.val.2)).isOpen_compl
  have hd (p : {p : I × I // p.1 ≠ p.2}) :
      Dense {x : I → Cantor | x p.val.1 ≠ x p.val.2} := dense_distinct_coords p.property
  let _ : PolishSpace (I → Cantor) := PolishSpace.mk
  have h := dense_iInter_of_isOpen ho hd
  apply h.mono
  intro x hx i j hij
  by_contra hn
  exact (mem_iInter.mp hx ⟨(i,j),hn⟩) hij

/-- Finite jointly open steering with literally one common tail. The
old symbol valuations are jointly movable inside the initial open
box, not chosen separately for each order. A finite clopen certificate
guarantees every required test for every completion of the suffix. -/
theorem finite_common_suffix {A L : Type*} [Countable A] [Finite L]
    {n : ℕ} (w : L → Fin n ↪ A) (U : L → Set (ℕ → Cantor))
    (ho : ∀ l, IsOpen (U l)) (hd : ∀ l, Dense (U l))
    {O : Set (A ⊕ ℕ → Cantor)} (hO : IsOpen O) (hOn : O.Nonempty) :
    ∃ x : A ⊕ ℕ → Cantor, Injective x ∧ ∃ F : Finset (A ⊕ ℕ), ∃ N : ℕ,
      ∀ y, (∀ j ∈ F, y j ∈ PiNat.cylinder (x j) N) →
        y ∈ O ∧ ∀ l, readSuffix (w l) y ∈ U l := by
  classical
  let V := ⋂ l, readSuffix (w l) ⁻¹' U l
  have hVopen : IsOpen V := isOpen_iInter_of_finite fun l => (ho l).preimage (continuous_readSuffix _)
  have hVdense : Dense V := by
    let _ : PolishSpace (A ⊕ ℕ → Cantor) := PolishSpace.mk
    exact dense_iInter_of_isOpen (fun l => (ho l).preimage (continuous_readSuffix _))
      (fun l => (hd l).preimage (isOpenMap_readSuffix _))
  obtain ⟨x,hxV,hxO⟩ := hVdense.exists_mem_open hO hOn
  obtain ⟨z,hzi,hzO,hzV⟩ := dense_injective_array.exists_mem_open (hO.inter hVopen)
    (⟨x,hxO,hxV⟩ : (O ∩ V).Nonempty)
  obtain ⟨F,B,hB,hsub⟩ := isOpen_pi_iff.mp (hO.inter hVopen) z ⟨hzO,hzV⟩
  have hloc (j) (hj : j ∈ F) := JPCube.exists_prefix (hB j hj).1 (hB j hj).2 0
  let k : A ⊕ ℕ → ℕ := fun j => if hj : j ∈ F then (hloc j hj).choose else 0
  let N := F.sup k
  refine ⟨z,hzi,F,N,fun y hy => ?_⟩
  have hyB : y ∈ (F : Set (A ⊕ ℕ)).pi B := by
    intro j hj
    have he : k j ≤ N := Finset.le_sup hj
    apply (hloc j hj).choose_spec.2
    apply PiNat.mem_cylinder_iff.mpr
    intro i hi
    have hj' : j ∈ F := hj
    have hlt : i < k j := by simpa only [k,dite_eq_left hj'] using hi
    exact PiNat.mem_cylinder_iff.mp (hy j hj) i (hlt.trans_le he)
  have hyOV := hsub hyB
  exact ⟨hyOV.1,fun l => mem_iInter.mp hyOV.2 l⟩

end InvariantsUniversality.MarkedSuffix
