import IU1077Algebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
open scoped Classical
namespace IU1077
noncomputable section
open Function

/-- Finite averaging operators with explicit control of the support. -/
structure Average (A : Type) where
  get : (A → ℝ) → ℝ
  const : ∀ r, get (fun _ => r) = r
  add : ∀ f g, get (fun a => f a + g a) = get f + get g
  support : Finset A
  compare : ∀ f g, (∀ a ∈ support, f a ≤ g a) → get f ≤ get g

variable {A B : Type}

theorem Average.mono (M : Average A) {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    M.get f ≤ M.get g := M.compare _ _ (fun a _ => h a)

theorem Average.bounds (M : Average A) {f : A → ℝ} (h : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    0 ≤ M.get f ∧ M.get f ≤ 1 :=
  ⟨(M.const 0).symm.le.trans (M.mono fun a => (h a).1),
    (M.mono fun a => (h a).2).trans (M.const 1).le⟩

theorem Average.sum (M : Average A) {ι : Type} (s : Finset ι) (f : ι → A → ℝ) :
    M.get (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, M.get (f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, M.const]
  | @insert i s hi ih => simp only [Finset.sum_insert hi,M.add,ih]

def Approx [Group A] (M : Average A) (s : Finset A) (ε : ℝ) : Prop :=
  ∀ b ∈ s, ∀ f : A → ℝ, (∀ a, 0 ≤ f a ∧ f a ≤ 1) →
    M.get (fun a => f (a*b)) ≤ M.get f + ε

def Averages (A : Type) [Group A] : Prop :=
  ∀ s : Finset A, ∀ ε : ℝ, 0 < ε → ∃ M : Average A, Approx M s ε

def point (a : A) : Average A where
  get f := f a
  const _ := rfl
  add _ _ := rfl
  support := {a}
  compare _ _ h := h a (Finset.mem_singleton_self a)

def block [Group A] (M : Average A) (a : A) (n : ℕ) (hn : 0 < n) : Average A where
  get f := (∑ i ∈ Finset.range n, M.get (fun x => f (x * a^i))) / (n:ℝ)
  const r := by
    simp only [M.const, Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')
  add f g := by simp only [M.add,Finset.sum_add_distrib,add_div]
  support := (Finset.range n).biUnion fun i => M.support.image (fun x => x*a^i)
  compare f g h := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    refine Finset.sum_le_sum fun i hi => M.compare _ _ fun x hx => ?_
    exact h _ (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image_of_mem _ hx⟩)

theorem abelian_averages [Group A] (hc : ∀ a b : A, a*b = b*a) : Averages A := by
  intro s ε he
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  have hp : 0 < (n:ℝ) := lt_trans (one_div_pos.mpr he) hn
  have hn' : 0 < n := Nat.cast_pos.mp hp
  induction s using Finset.induction_on with
  | empty => exact ⟨point 1,fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert a s _ ih =>
    obtain ⟨M,hM⟩ := ih
    refine ⟨block M a n hn',?_⟩
    intro b hb f hf
    change (∑ i ∈ Finset.range n, M.get (fun x => f (x * a^i * b))) / (n:ℝ) ≤
      (∑ i ∈ Finset.range n, M.get (fun x => f (x * a^i))) / (n:ℝ) + ε
    rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ hp, ← Finset.sum_sub_distrib]
    rcases Finset.mem_insert.mp hb with rfl|h
    · let v (i : ℕ) := M.get (fun x => f (x * b^i))
      have hv (i : ℕ) : 0 ≤ v i ∧ v i ≤ 1 := M.bounds (fun _ => hf _)
      have ht : (∑ i ∈ Finset.range n,
          (M.get (fun x => f (x * b^i * b)) - M.get (fun x => f (x * b^i)))) =
          v n - v 0 := by
        simpa only [v,pow_succ,mul_assoc] using Finset.sum_range_sub v n
      rw [ht]
      linarith [(div_lt_iff₀ he).mp hn,(hv n).2,(hv 0).1]
    calc
      _ ≤ ∑ _ ∈ Finset.range n, ε := by
        apply Finset.sum_le_sum
        intro i _
        have hi := hM b h (fun x => f (x*a^i)) (fun x => hf _)
        simp only [mul_assoc,hc b (a^i)] at hi ⊢
        linarith
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,mul_comm]

def blend (M : Average A) (N : Average B) {C : Type} (r : A → B → C) : Average C where
  get f := N.get fun b => M.get fun a => f (r a b)
  const _ := by simp only [M.const,N.const]
  add _ _ := by simp only [M.add,N.add]
  support := N.support.biUnion fun b => M.support.image (fun a => r a b)
  compare f g h := N.compare _ _ fun b hb => M.compare _ _ fun a ha =>
    h _ (Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_image_of_mem _ ha⟩)

/-- Finite averages for extensions, using one common family of kernel moves. -/
theorem extension_averages [Group A] [Group B] (p : A →* B) (hp : Surjective p)
    (hk : Averages p.ker) (hb : Averages B) : Averages A := by
  intro s ε he
  obtain ⟨N,hN⟩ := hb (s.image p) (ε/2) (by linarith)
  let r := surjInv hp
  let d (b : B) (a : A) : p.ker :=
    ⟨r b * a * (r (b * p a))⁻¹,MonoidHom.mem_ker.mpr (by
      unfold r
      rw [map_mul,map_inv,map_mul,surjInv_eq hp,surjInv_eq hp,mul_inv_cancel])⟩
  obtain ⟨M,hM⟩ := hk (N.support.biUnion fun b => s.image (d b)) (ε/2) (by linarith)
  refine ⟨blend M N (fun k b => k.val * r b),?_⟩
  intro a ha f hf
  let F (b : B) := M.get (fun k => f (k.val * r b))
  have hF : ∀ b, 0 ≤ F b ∧ F b ≤ 1 := fun _ => M.bounds (fun _ => hf _)
  have h1 := hN _ (Finset.mem_image_of_mem _ ha) F hF
  have h2 : N.get (fun b => M.get (fun k => f (k.val * r b * a))) ≤
      N.get (fun b => F (b * p a) + ε/2) := by
    apply N.compare
    intro b hb'
    have hmem : d b a ∈ N.support.biUnion (fun z => s.image (d z)) :=
      Finset.mem_biUnion.mpr ⟨b,hb',Finset.mem_image_of_mem _ ha⟩
    have hh := hM _ hmem (fun k => f (k.val * r (b * p a))) (fun _ => hf _)
    simpa only [d,Subgroup.coe_mul,mul_assoc,inv_mul_cancel,mul_one,F] using hh
  rw [N.add,N.const] at h2
  change N.get (fun b => M.get (fun k => f (k.val * r b * a))) ≤ N.get F + ε
  linarith

end
end IU1077
