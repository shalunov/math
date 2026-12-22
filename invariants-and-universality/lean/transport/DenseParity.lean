module

public import TopologyLimit
public import Mathlib.Topology.MetricSpace.PiNat

@[expose] public section

open Set Function Filter MeasureTheory TopologicalSpace
open scoped Topology

namespace InvariantsUniversality.HKLFusion

open HKLColoring HKLTerminal

theorem cut_eq_cut_iff (x y : Cantor) (n : ℕ) :
    cut x n = cut y n ↔ ∀ j < n, x j = y j := by
  constructor
  · intro h j hj
    have hh := congrArg (wordList n) h
    rw [wordList_cut,wordList_cut] at hh
    exact congrFun (List.ofFn_injective hh) ⟨j,hj⟩
  · intro h
    apply wordList_injective n
    rw [wordList_cut,wordList_cut]
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    simpa only [List.getElem_ofFn] using h j (by simpa using hj)

theorem cut_prefix_of_le {n k : ℕ} {x y : Cantor} (hkn : n ≤ k)
    (h : cut x k = cut y k) : cut x n = cut y n :=
  (cut_eq_cut_iff x y n).mpr fun j hj => (cut_eq_cut_iff x y k).mp h j (hj.trans_le hkn)

theorem continuous_prefixed {n : ℕ} (w : Word n) : Continuous (prefixed w) := by
  refine continuous_pi fun j => ?_
  by_cases hj : j < n
  · simpa only [prefixed,dite_eq_left hj] using
      (continuous_const (X := Cantor) (y := (wordList n w)[j]'(by rw [wordList_length]; exact hj)))
  · simpa only [prefixed,dite_eq_right hj] using
      (continuous_apply (A := fun _ : ℕ => Bool) (j-n))

def shift (n : ℕ) (x : Cantor) : Cantor := fun j => x (n+j)

theorem continuous_shift (n : ℕ) : Continuous (shift n) :=
  continuous_pi fun j => continuous_apply (n+j)

@[simp] theorem shift_prefixed {n : ℕ} (w : Word n) (x : Cantor) :
    shift n (prefixed w x) = x :=
  funext fun j => prefixed_tail w x j

theorem prefixed_shift_of_cut {n : ℕ} (w : Word n) (x : Cantor) (h : cut x n = w) :
    prefixed w (shift n x) = x := by
  funext j
  by_cases hj : j < n
  · exact (cut_eq_cut_iff _ _ _).mp ((cut_prefixed _ _).trans h.symm) j hj
  · simp only [prefixed,dite_eq_right hj,shift]
    exact congrArg x (by omega : n + (j-n) = j)

theorem isOpenMap_prefixed {n : ℕ} (w : Word n) : IsOpenMap (prefixed w) := by
  intro U hU
  have he : prefixed w '' U = (fun x : Cantor => cut x n) ⁻¹' {w} ∩ shift n ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨cut_prefixed w y,by simpa only [mem_preimage,shift_prefixed] using hy⟩
    · rintro ⟨hx,hy⟩
      exact ⟨shift n x,hy,prefixed_shift_of_cut w x hx⟩
  rw [he]
  exact ((isOpen_discrete {w}).preimage (continuous_cut n)).inter
    (hU.preimage (continuous_shift n))

theorem continuous_branch {X : Type*} (D : Diagram X) (k : ℕ) (i : Bool) :
    Continuous (branch D k i) := continuous_prefixed _

theorem isOpenMap_branch {X : Type*} (D : Diagram X) (k : ℕ) (i : Bool) :
    IsOpenMap (branch D k i) := isOpenMap_prefixed _

/-- Miller's two specified dense sets of literal head words or head pairs,
written using the equal-length prefixes that form a basis of both spaces. -/
def RichHeads (h : (n : ℕ) → Bool → Word n) : Prop :=
  (∀ m (u : Word m), ∃ k, m ≤ k ∧ k % 2 = 0 ∧
    cut (prefixed (h k false) (fun _ => false)) m = u) ∧
  (∀ m (u v : Word m), ∃ k, m ≤ k ∧ k % 2 ≠ 0 ∧
    cut (prefixed (h k false) (fun _ => false)) m = u ∧
    cut (prefixed (h k true) (fun _ => false)) m = v)

theorem cut_branch_of_le {X : Type*} (D : Diagram X) {m k : ℕ} (hm : m ≤ k)
    (i : Bool) (x : Cantor) :
    cut (branch D k i x) m = cut (prefixed (D.head k i) (fun _ => false)) m := by
  have hh : cut (branch D k i x) k = D.head k i := by
    have h := cut_prefixed (snoc (D.head k i) i) x
    change snoc (cut (branch D k i x) k) (branch D k i x k) = snoc (D.head k i) i at h
    exact congrArg (fun p : Word (k+1) => p.1) h
  exact cut_prefix_of_le hm (hh.trans (cut_prefixed _ _).symm)

theorem exists_cut_neighborhood {U : Set Cantor} (hU : IsOpen U)
    {x : Cantor} (hx : x ∈ U) :
    ∃ m, ∀ y, cut y m = cut x m → y ∈ U := by
  obtain ⟨_,⟨a,m,rfl⟩,ha,hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).exists_subset_of_mem_open hx hU
  refine ⟨m,fun y hy => hsub (PiNat.mem_cylinder_iff.mpr ?_)⟩
  exact fun j hj => ((cut_eq_cut_iff y x m).mp hy j hj).trans (PiNat.mem_cylinder_iff.mp ha j hj)

theorem exists_even_branches_in_open {X : Type*} (D : Diagram X)
    (hEq : ∀ k, k % 2 = 0 → D.head k false = D.head k true)
    (hD : RichHeads D.head) {U : Set Cantor} (hU : IsOpen U) (hn : U.Nonempty) :
    ∃ k, k % 2 = 0 ∧ ∀ x i, branch D k i x ∈ U := by
  obtain ⟨u,hu⟩ := hn
  obtain ⟨m,hm⟩ := exists_cut_neighborhood hU hu
  obtain ⟨k,hkm,hk,hhead⟩ := hD.1 m (cut u m)
  refine ⟨k,hk,fun x i => hm _ ((cut_branch_of_le D hkm i x).trans ?_)⟩
  cases i
  · exact hhead
  · rwa [← hEq k hk]

theorem exists_odd_branches_in_opens {X : Type*} (D : Diagram X)
    (hD : RichHeads D.head) {U V : Set Cantor}
    (hU : IsOpen U) (hV : IsOpen V) (hUn : U.Nonempty) (hVn : V.Nonempty) :
    ∃ k, k % 2 ≠ 0 ∧ ∀ x, branch D k false x ∈ U ∧ branch D k true x ∈ V := by
  obtain ⟨u,hu⟩ := hUn
  obtain ⟨v,hv⟩ := hVn
  obtain ⟨m,hm⟩ := exists_cut_neighborhood hU hu
  obtain ⟨n,hn⟩ := exists_cut_neighborhood hV hv
  let l := max m n
  obtain ⟨k,hkl,hk,h0,h1⟩ := hD.2 l (cut u l) (cut v l)
  exact ⟨k,hk,fun x => ⟨hm _ (cut_prefix_of_le (le_max_left m n)
    ((cut_branch_of_le D hkl false x).trans h0)),
    hn _ (cut_prefix_of_le (le_max_right m n) ((cut_branch_of_le D hkl true x).trans h1))⟩⟩

/-- Exists for the original unparameterized local dichotomy, with the
length tied to the index and the literal prescribed parity. -/
theorem exists_richHeads : ∃ h : (n : ℕ) → Bool → Word n,
    RichHeads h ∧ ∀ k, k % 2 = 0 → h k false = h k true := by
  classical
  let T := Σ n : ℕ, Word n × Word n
  let : Nonempty T := ⟨⟨0,(),()⟩⟩
  obtain ⟨e,he⟩ := exists_surjective_nat T
  let head (k : ℕ) (i : Bool) : Word k :=
    let t := e (Nat.unpair (k/2)).1
    cut (prefixed (if k % 2 = 0 ∨ i = false then t.2.1 else t.2.2) (fun _ => false)) k
  have hHead (j m r : ℕ) (hr : r < 2) (i : Bool) :
      let k := 2 * Nat.pair j m + r
      head k i = cut (prefixed (if r = 0 ∨ i = false then (e j).2.1 else (e j).2.2)
        (fun _ => false)) k := by
    let k := 2 * Nat.pair j m + r
    change head k i = _
    have hdiv : k / 2 = Nat.pair j m := by
      simp only [k,Nat.mul_add_div (by decide : 0 < 2),Nat.div_eq_of_lt hr,add_zero]
    have hmod : k % 2 = r := by dsimp [k]; omega
    have hi : (Nat.unpair (k/2)).1 = j := by rw [hdiv,Nat.unpair_pair]
    unfold head
    dsimp only
    rw [hi,hmod]
  have hm (j m r : ℕ) : m ≤ 2 * Nat.pair j m + r := by
    have hh := Nat.right_le_pair j m
    omega
  refine ⟨head,⟨?_,?_⟩,?_⟩
  · intro m u
    obtain ⟨j,hj⟩ := he (⟨m,u,u⟩ : T)
    let k := 2 * Nat.pair j m + 0
    have hEq : head k false = cut (prefixed u (fun _ => false)) k := by
      have hh := hHead j m 0 (by decide) false
      exact (show head k false = cut (prefixed (e j).2.1 (fun _ => false)) k by
        simpa only [or_true,ite_true] using hh).trans
        (congrArg (fun t : T => cut (prefixed t.2.1 (fun _ => false)) k) hj)
    refine ⟨k,hm j m 0,by dsimp [k]; omega,?_⟩
    have hCut : cut (prefixed (head k false) (fun _ => false)) k =
        cut (prefixed u (fun _ => false)) k := (cut_prefixed _ _).trans hEq
    exact (cut_prefix_of_le (hm j m 0) hCut).trans (cut_prefixed _ _)
  · intro m u v
    obtain ⟨j,hj⟩ := he (⟨m,u,v⟩ : T)
    let k := 2 * Nat.pair j m + 1
    have hEq0 : head k false = cut (prefixed u (fun _ => false)) k := by
      have hh := hHead j m 1 (by decide) false
      exact (show head k false = cut (prefixed (e j).2.1 (fun _ => false)) k by
        simpa only [or_true,ite_true] using hh).trans
        (congrArg (fun t : T => cut (prefixed t.2.1 (fun _ => false)) k) hj)
    have hEq1 : head k true = cut (prefixed v (fun _ => false)) k := by
      have hh := hHead j m 1 (by decide) true
      exact (show head k true = cut (prefixed (e j).2.2 (fun _ => false)) k by
        simpa only [Bool.true_eq_false,one_ne_zero,or_self,ite_false] using hh).trans
        (congrArg (fun t : T => cut (prefixed t.2.2 (fun _ => false)) k) hj)
    exact ⟨k,hm j m 1,by dsimp [k]; omega,
      (cut_prefix_of_le (hm j m 1) ((cut_prefixed _ _).trans hEq0)).trans (cut_prefixed _ _),
      (cut_prefix_of_le (hm j m 1) ((cut_prefixed _ _).trans hEq1)).trans (cut_prefixed _ _)⟩
  · intro k hk
    simp only [head,hk,true_or,ite_true]

end InvariantsUniversality.HKLFusion
end
