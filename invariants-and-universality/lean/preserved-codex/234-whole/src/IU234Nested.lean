import IU234ClipStep

/-! Nested positive dyadic residues, coherent clipped stages, and diagonal limit. -/
open Set Filter Topology Function
open InvariantsUniversality.PrimeExtension InvariantsUniversality.Resampling
open scoped Classical
noncomputable section
namespace IU234.Direct

def residue (k r : ℕ) : Set ℕ := {i | i % 2^k = r}

theorem children (k r : ℕ) (hr : r < 2^k) :
    residue k r = residue (k+1) r ∪ residue (k+1) (r + 2^k) := by
  ext i
  change i % 2^k = r ↔ i % 2^(k+1) = r ∨ i % 2^(k+1) = r + 2^k
  rw [← Nat.mod_mod_of_dvd i (Nat.pow_dvd_pow 2 (Nat.le_succ k))]
  have ub := Nat.mod_lt i (show 0 < 2^(k+1) by positivity)
  generalize i % 2^(k+1) = j at *
  rw [pow_succ] at ub
  by_cases h : j < 2^k
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (le_of_not_gt h), Nat.mod_eq_of_lt (show j-2^k < 2^k by omega)]
    omega

variable {K : BitIdeal ℕ}
structure Node (K : BitIdeal ℕ) (k : ℕ) where
  r : ℕ
  lt : r < 2^k
  pos : residue k r ∉ K.sets
  m : ℕ
  p : Tape

structure Link {k : ℕ} (a : Node K k) (b : Node K (k+1)) (G : Set Tape) : Prop where
  nest : residue (k+1) b.r ⊆ residue k a.r
  inc : a.m < b.m
  legal : Allowed a.p a.m (residue k a.r) b.p
  exclude : ∀ x, Allowed a.p a.m (residue k a.r) x → Ag b.m x b.p → x ∉ G

theorem step (mk : K.Borel) (fin : K.ContainsFinite) {k : ℕ}
    (a : Node K k) {G : Set Tape} (g : IsGδ G) (sub : G ⊆ K.codes) :
    ∃ b : Node K (k+1), Link a b G := by
  obtain ⟨n,q,inc,legal,ex⟩ := cylinder_step K mk fin a.p a.m a.pos g sub
  have eq := children k a.r a.lt
  have lr := a.lt
  by_cases l : residue (k+1) a.r ∈ K.sets
  · have h : residue (k+1) (a.r+2^k) ∉ K.sets :=
      fun h => a.pos (eq.symm ▸ K.union_mem l h)
    refine ⟨⟨a.r+2^k,by rw [pow_succ]; omega,h,n,q⟩,?_,inc,legal,ex⟩
    exact subset_union_right.trans eq.symm.subset
  · refine ⟨⟨a.r,by rw [pow_succ]; omega,l,n,q⟩,?_,inc,legal,ex⟩
    exact subset_union_left.trans eq.symm.subset

structure Branch (K : BitIdeal ℕ) (G : ℕ → Set Tape) where
  a : ∀ k, Node K k
  ok : ∀ k, Link (a k) (a (k+1)) (G k)

def build (mk : K.Borel) (fin : K.ContainsFinite) (proper : K.Proper)
    {G : ℕ → Set Tape} (g : ∀ k, IsGδ (G k)) (sub : ∀ k, G k ⊆ K.codes) :
    Branch K G :=
  let init : Node K 0 :=
    ⟨0,by decide,by rw [show residue 0 0 = univ from eq_univ_of_forall (fun i => Nat.mod_one i)]; exact proper,0,zero⟩
  let a : ∀ k, Node K k := Nat.rec init
    (fun k s => Classical.choose (step mk fin s (g k) (sub k)))
  ⟨a,fun k => Classical.choose_spec (step mk fin (a k) (g k) (sub k))⟩

namespace Branch
variable {G : ℕ → Set Tape} (b : Branch K G)
def len (k : ℕ) := (b.a k).m
def point : Tape := fun i => (b.a (i+1)).p i

theorem growth : StrictMono b.len :=
  strictMono_nat_of_lt_succ fun k => (b.ok k).inc

theorem descend {k l : ℕ} (h : k ≤ l) :
    residue l (b.a l).r ⊆ residue k (b.a k).r := by
  induction l, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ j _ ih => exact (b.ok j).nest.trans ih

theorem fixed {k l i : ℕ} (h : k ≤ l) (hi : i < b.len k) :
    (b.a l).p i = (b.a k).p i := by
  induction l, h using Nat.le_induction with
  | base => rfl
  | succ j hj ih => exact ((b.ok j).legal.1 _ (hi.trans_le (b.growth.monotone hj))).trans ih

theorem limit_agrees (k : ℕ) : Ag (b.len k) b.point (b.a k).p := by
  intro i hi
  rcases le_total k (i+1) with h|h
  · exact b.fixed h hi
  · exact (b.fixed h (Nat.lt_of_succ_le (b.growth.id_le (i+1)))).symm

theorem tail (k i : ℕ) (lo : b.len k ≤ i) (hi : b.point i = true) :
    i ∈ residue k (b.a k).r := by
  have ex : ∃ l, i < b.len l := ⟨i+1,Nat.lt_of_succ_le (b.growth.id_le _)⟩
  have upper := Nat.find_spec ex
  have kl := b.growth.lt_iff_lt.mp (lo.trans_lt upper)
  generalize hn : Nat.find ex = n at upper kl
  cases n with
  | zero => omega
  | succ j =>
    have lower : b.len j ≤ i := le_of_not_gt (Nat.find_min ex (show j < Nat.find ex by omega))
    apply b.descend (show k ≤ j by omega)
    exact (b.ok j).legal.2 i lower ((b.limit_agrees (j+1) i upper).symm.trans hi)

theorem misses (k : ℕ) : b.point ∉ G k :=
  (b.ok k).exclude b.point ⟨b.limit_agrees k,b.tail k⟩ (b.limit_agrees (k+1))

end Branch
end IU234.Direct
