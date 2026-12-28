import IUNormalize

/-!
There are at most d partially filled coordinates in each normalized
profile. One of d+1 bands is empty. A bounded step between two ideals
with the same empty band preserves the entire threshold signature.
-/
noncomputable section
open scoped Classical
open Finset MedianCore.Chains
namespace IUMedian.Thin
variable {I : Type*} [PartialOrder I] {P A : Finset I} {d n : ℕ} {h k : I}

variable {Q J K : Finset I} {U : Finset I → I → ℕ} {r : ℕ}

theorem amplify (a n : ℕ) : (a+n) * a^n ≤ a * (a+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have b := Nat.mul_le_mul_right (a+1) ih
    rw [mul_assoc a, ← pow_succ] at b
    apply le_trans _ b
    rw [pow_succ, ← mul_assoc, mul_right_comm _ (a^n) _, mul_right_comm _ (a^n) _]
    apply Nat.mul_le_mul_right
    rw [← add_assoc, add_mul, mul_add (a+n) a]
    simp

def steps (d r : ℕ) := ((d+1)*r) * L d + 1

theorem gap (d r : ℕ) :
    (d+1)*((L d)^(steps d r) * r) < (L d+1)^(steps d r) := by
  let a := L d
  let n := steps d r
  change (d+1)*(a^n * r) < (a+1)^n
  by_cases z : a = 0
  · have hn : n ≠ 0 := Nat.succ_ne_zero _
    simp [z,hn]
  have pa : 0 < a := Nat.pos_of_ne_zero z
  have lt : a*((d+1)*r) < a+n := by
    rw [mul_comm a]
    unfold n steps a
    omega
  have t := (Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos pa)).trans_le (amplify a n)
  rw [mul_assoc a, mul_assoc (d+1), mul_comm r] at t
  exact Nat.lt_of_mul_lt_mul_left t

def Safe (Q : Finset I) (g i : ℕ) (u : I → ℕ) :=
  ∀ h ∈ Q, i*g < u h → (i+1)*g < u h

def view (Q : Finset I) (g i : ℕ) (u : I → ℕ) := Q.filter (fun h => i*g < u h)

theorem band (hp : Profile P d n Q U) (ht : Tight P d n Q U) (hj : Ideal P d J)
    {g : ℕ} (b : (d+1)*g < (L d+1)^n) : ∃ i : Fin (d+1), Safe Q g i.val (U J) := by
  by_contra! no
  have ex (i : Fin (d+1)) : ∃ h ∈ Q, i.val*g < U J h ∧ U J h ≤ (i.val+1)*g := by
    specialize no i
    unfold Safe at no
    push Not at no
    exact no
  choose f hf hl hu using ex
  have inc (i j : Fin (d+1)) (l : i < j) : U J (f i) < U J (f j) :=
    (hu i).trans_lt ((Nat.mul_le_mul_right g l).trans_lt (hl j))
  have inj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i j with h|h|h
    · exact ((inc i j h).ne (congrArg (U J) e)).elim
    · exact h
    · exact ((inc j i h).ne (congrArg (U J) e.symm)).elim
  have p (i : Fin (d+1)) : 0 < U J (f i) := (Nat.zero_le _).trans_lt (hl i)
  have s : univ.image f ⊆ J := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact by_contradiction (fun e => (p i).ne' (hp.zero _ hj _ (hf i) e))
  have a : Anti (univ.image f) := by
    intro h hh k hk le
    obtain ⟨i,_,rfl⟩ := mem_image.mp hh
    obtain ⟨j,_,rfl⟩ := mem_image.mp hk
    have l := ht J hj _ (hf i) _ (hf j) le (p j)
    exact ((hu i).trans_lt ((Nat.mul_le_mul_right g i.isLt).trans_lt b)).ne l
  have c := hj.2.1 _ s a
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at c
  omega

theorem coord (hp : Profile P d n Q U) (hj : Ideal P d J) (hk : Ideal P d K)
    (dist : (J \ K).card ≤ r) (hh : h ∈ Q) :
    U J h ≤ U K h + (L d)^n * r := by
  have s := hj.inter hk
  have t := hp.lip _ _ s hj inter_subset_left
  have l := hp.mono _ _ s hj inter_subset_left
  have q := hp.mono _ _ s hk inter_subset_right _ hh
  have eq : J \ (J ∩ K) = J \ K := by ext; simp
  rw [eq] at t
  have v := Nat.mul_le_mul_left ((L d)^n) dist
  have sj := add_sum_erase _ (U J) hh
  have sk := add_sum_erase _ (U (J ∩ K)) hh
  have b : ∑ i ∈ Q.erase h, U (J ∩ K) i ≤ ∑ i ∈ Q.erase h, U J i :=
    sum_le_sum (fun _ e => l _ (mem_of_mem_erase e))
  omega

theorem view_sub (hp : Profile P d n Q U) (hj : Ideal P d J) (hk : Ideal P d K)
    (dist : (J \ K).card ≤ r) {i : ℕ} (t : Safe Q ((L d)^n * r) i (U J)) :
    view Q ((L d)^n * r) i (U J) ⊆ view Q ((L d)^n * r) i (U K) := by
  intro h hh
  obtain ⟨a,b⟩ := mem_filter.mp hh
  have q := t h a b
  rw [Nat.succ_mul] at q
  have := coord hp hj hk dist a
  exact mem_filter.mpr ⟨a,by omega⟩

theorem view_back (hp : Profile P d n Q U) (hj : Ideal P d J) (hk : Ideal P d K)
    {g i : ℕ} (lt : i*g < (L d+1)^n) (v : view Q g i (U J) ⊆ view Q g i (U K)) :
    (J \ K).card ≤ recover d n (err d n) := by
  apply hp.back _ _ hj hk
  let S := J \ K
  let M := (L d + 1)^n
  have cb (h : I) (hh : h ∈ Q) : U J h + full 1 S h ≤ full M J h := by
    by_cases a : h ∈ J
    · by_cases b : h ∈ S
      · have u : U K h = 0 := hp.zero _ hk _ hh (mem_sdiff.mp b).2
        have l : U J h ≤ i*g := le_of_not_gt fun t => by
          have z := (mem_filter.mp (v (mem_filter.mpr ⟨hh,t⟩))).2
          omega
        simp only [full,ite_eq_left a,ite_eq_left b,M]
        omega
      · simpa [full,a,b,M] using hp.cap J hj h hh
    · have b : h ∉ S := fun t => a (mem_sdiff.mp t).1
      simp [hp.zero J hj h hh a,full,b]
  have c := sum_le_sum cb
  rw [sum_add_distrib,full_sum,full_sum,mul_one] at c
  have t := hp.rich J hj
  change (S ∩ Q).card ≤ _
  unfold M at c
  omega

end IUMedian.Thin
