import IUThinning
import Mathlib.Algebra.BigOperators.Ring.Finset
/-!
Integer rather than real-valued coordinates. One step multiplies
capacity by L+1, and increases total variation by a factor at most L.
No global choice of a coordinate system enters this calculation.
-/
noncomputable section
open scoped Classical
open Finset MedianCore.Chains
namespace IUMedian.Thin
variable {I : Type*} [PartialOrder I] {P A : Finset I} {d n : ℕ} {h k : I}

variable {J K Q : Finset I} {b M : ℕ}

def Ideal (P : Finset I) (d : ℕ) (J : Finset I) : Prop :=
  J ⊆ P ∧ Width J d ∧ ∀ h ∈ J, ∀ k ∈ P, k ≤ h → k ∈ J

theorem Ideal.cv (hj : Ideal P d J) : Within P J :=
  fun _ _ _ y _ z _ l => hj.2.2 _ y _ z l

theorem Ideal.slice (hj : Ideal P d J) (sub : Q ⊆ P) : Ideal Q d (J ∩ Q) :=
  ⟨inter_subset_right,hj.2.1.mono inter_subset_left,fun _ h _ k l =>
    mem_inter.mpr ⟨hj.2.2 _ (mem_inter.mp h).1 _ (sub k) l,k⟩⟩

theorem Ideal.inter (hj : Ideal P d J) (hk : Ideal P d K) : Ideal P d (J ∩ K) :=
  ⟨Subset.trans inter_subset_left hj.1,hj.2.1.mono inter_subset_left,
    fun _ h _ k l => mem_inter.mpr ⟨hj.2.2 _ (mem_inter.mp h).1 _ k l,
      hk.2.2 _ (mem_inter.mp h).2 _ k l⟩⟩

theorem Ideal.diff (hj : Ideal P d J) (hk : Ideal P d K) : Within P (J \ K) :=
  fun _ x _ y _ j l u => mem_sdiff.mpr ⟨hj.2.2 _ (mem_sdiff.mp y).1 _ j u,
    fun e => (mem_sdiff.mp x).2 (hk.2.2 _ e _ (hj.1 (mem_sdiff.mp x).1) l)⟩

def full (M : ℕ) (J : Finset I) (h : I) := if h ∈ J then M else 0

omit [PartialOrder I] in
theorem full_sum (M : ℕ) (P J : Finset I) : ∑ h ∈ P, full M J h = (J ∩ P).card * M := by
  have eq : P.filter (· ∈ J) = J ∩ P := by ext; simp [and_comm]
  simp only [full, ← sum_filter, eq,sum_const, nsmul_eq_mul,Nat.cast_id]

def raw (P Q : Finset I) (d : ℕ) (u : I → ℕ) (h : I) :=
  L d * u h + ∑ k ∈ donors P Q h, u k

def thin (P Q : Finset I) (d M : ℕ) (u : I → ℕ) (h : I) :=
  min ((L d + 1) * M) (raw P Q d u h)

theorem raw_sum (hc : Control P Q d) (hs : Narrow P d) (sq : Q ⊆ P) (u : I → ℕ) :
    ∑ h ∈ Q, raw P Q d u h ≤ L d * ∑ k ∈ P, u k := by
  have aux (k : I) (hk : k ∈ P) :
      ∑ h ∈ Q, (if k ∉ Q ∧ pays P Q h k then u k else 0) ≤
        if k ∈ Q then 0 else L d * u k := by
    by_cases b : k ∈ Q
    · simp [b]
    rw [ite_eq_right b, ← sum_filter, sum_const, nsmul_eq_mul,Nat.cast_id]
    have e : Q.filter (fun h => k ∉ Q ∧ pays P Q h k) =
        Q.filter (fun h => k ∈ donors P Q h) := by
      ext
      simp only [donors,mem_filter,hk,true_and]
    rw [e]
    exact Nat.mul_le_mul_right _ (pay_count hc hs sq hk)
  have r := sum_le_sum aux
  rw [sum_comm] at r
  unfold raw donors
  simp_rw [sum_filter]
  rw [sum_add_distrib,← mul_sum]
  apply (Nat.add_le_add_left r _).trans
  have e : L d * ∑ k ∈ Q, u k = ∑ k ∈ P, if k ∈ Q then L d * u k else 0 := by
    rw [← sum_filter, mul_sum, filter_mem_eq_inter, inter_eq_right.mpr sq]
  rw [e, ← sum_add_distrib, mul_sum]
  exact sum_le_sum (fun k _ => by split <;> simp)

theorem thin_inc {u v : I → ℕ} (e : ∀ h ∈ P, u h ≤ v h) (h : I) (hh : h ∈ P) :
    thin P Q d M u h ≤ thin P Q d M v h :=
  min_le_min le_rfl (Nat.add_le_add (Nat.mul_le_mul_left _ (e _ hh))
    (sum_le_sum (fun _ a => e _ (mem_filter.mp a).1)))

theorem contract (hc : Control P Q d) (hs : Narrow P d) (sq : Q ⊆ P)
    {u v : I → ℕ} (e : ∀ h ∈ P, u h ≤ v h)
    (c : ∑ h ∈ P, v h ≤ ∑ h ∈ P, u h + b) (M : ℕ) :
    ∑ h ∈ Q, thin P Q d M v h ≤ (∑ h ∈ Q, thin P Q d M u h) + L d * b := by
  let w (h : I) := v h - u h
  have add (h : I) (hh : h ∈ P) : v h = u h + w h :=
    (Nat.add_sub_of_le (e h hh)).symm
  have su : ∑ h ∈ P, w h ≤ b := by
    rw [sum_congr rfl add,sum_add_distrib] at c
    omega
  have t (h : I) (hh : h ∈ Q) :
      thin P Q d M v h ≤ thin P Q d M u h + raw P Q d w h := by
    have a : raw P Q d v h = raw P Q d u h + raw P Q d w h := by
      unfold raw
      rw [add h (sq hh),Nat.mul_add,sum_congr (s₁ := donors P Q h) (f:=v) rfl
        (fun i hi => add i (mem_filter.mp hi).1),sum_add_distrib]
      omega
    unfold thin
    omega
  apply (sum_le_sum t).trans
  rw [sum_add_distrib]
  exact Nat.add_le_add_left ((raw_sum hc hs sq w).trans (Nat.mul_le_mul_left _ su)) _

theorem thin_zero {u : I → ℕ} (hj : Ideal P d J) (zero : ∀ k ∈ P, k ∉ J → u k = 0)
    (hp : h ∈ P) (hn : h ∉ J) : thin P Q d M u h = 0 := by
  have e : ∑ k ∈ donors P Q h, u k = 0 := by
    apply sum_eq_zero
    intro k hk
    obtain ⟨a,_,l,_⟩ := mem_filter.mp hk
    exact zero k a (fun t => hn (hj.2.2 k t h hp l.le))
  simp [thin,raw,e,zero h hp hn]

def loss (d M b : ℕ) := L d * b + L d * ((L d + 1) * M)

theorem deficit (hc : Control P Q d) (hs : Narrow P d) (sq : Q ⊆ P)
    {u : I → ℕ} (hj : Ideal P d J) (cap : ∀ k ∈ P, u k ≤ M)
    (zero : ∀ k ∈ P, k ∉ J → u k = 0) (defi : J.card * M ≤ (∑ k ∈ P, u k) + b) :
    (J ∩ Q).card * ((L d + 1) * M) ≤
      (∑ h ∈ Q, thin P Q d M u h) + loss d M b := by
  let R := (L d + 1) * M
  have e (k : I) (hk : k ∈ P) : u k ≤ full M J k := by
    by_cases a : k ∈ J
    · simpa [full,a] using cap k hk
    · simp [full,a,zero k hk a]
  have s : ∑ k ∈ P, full M J k ≤ (∑ k ∈ P, u k) + b := by
    rwa [full_sum, inter_eq_left.mpr hj.1]
  have c := contract hc hs sq e s M
  have t := top_bound hc hj.1 hj.cv hj.2.1
  have pt (i : I) (hi : i ∈ Q) :
      full R J i ≤ thin P Q d M (full M J) i + full R (topPart Q J) i := by
    by_cases a : i ∈ J
    · by_cases it : i ∈ topPart Q J
      · simp [full,it,a]
      obtain ⟨j,hj',don⟩ := pay_exists hj.1 hj.cv a hi it
      have l : M ≤ ∑ k ∈ donors P Q i, full M J k := by
        have m := single_le_sum (f:=full M J) (fun _ _ => Nat.zero_le _) don
        simpa [full,hj'] using m
      change full R J i ≤ min R (L d * full M J i + _) + _
      rw [show full R J i = R by simp [full,a],
          show full M J i = M by simp [full,a]]
      apply le_trans _ (Nat.le_add_right _ _)
      exact le_min le_rfl (by unfold R; rw [Nat.add_mul,one_mul]; omega)
    · simp [full,a]
  have p := sum_le_sum pt
  rw [sum_add_distrib,full_sum,full_sum] at p
  have v := Nat.mul_le_mul_right R ((card_le_card (inter_subset_left
    (s₁:=topPart Q J) (s₂:=Q))).trans t)
  change _ * R ≤ _ + (L d * b + L d * R)
  omega

end IUMedian.Thin
