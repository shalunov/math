import IntegralOrder1636
import IntegralDivisors1636

/-! A local direct sum is maintained with all integer division tests.
On adding a summand, first project a relation to the quotient, then
subtract the contribution of the new summand. -/
noncomputable section
namespace IU.Model1636.Integral
open IU1632
open scoped Classical
variable {A M J : Type} [CompleteBooleanAlgebra A] [AddCommGroup M] {p q : A}
  {x y : M} {u v : Word J} {s : Permits A J} {R : Action A M} {g : J → M} {d : J → ℕ}

structure Pure (R : Action A M) (g : J → M) (d : J → ℕ) (s : Permits A J) : Prop where
  killed : ∀ i r, (i,r) ∈ s → (d i : ℤ) • R.cut r (g i) = 0
  division : ∀ q : A, ⊥ < q → ∀ u, active s q u → ∀ t : ℤ, ∀ y : M,
    R.cut q (eval g u) = t • R.cut q y → ∀ i, ∃ b : ℤ, (d i : ℤ) ∣ u i - t*b

namespace Pure
variable (h : Pure R g d s)
include h

theorem kill {i : J} {k : ℤ} (hi : ∃ r, (i,r) ∈ s ∧ q ≤ r) (hd : (d i : ℤ) ∣ k) :
    k • R.cut q (g i) = 0 := by
  obtain ⟨r,hr,hqr⟩ := hi
  obtain ⟨b,rfl⟩ := hd
  rw [mul_comm, mul_smul, ← R.down hqr (g i), ← map_zsmul,h.killed i r hr,map_zero,smul_zero]

theorem lift (hq : ⊥ < q) (ha : active s q u) (t : ℤ) (x : M)
    (he : R.cut q (eval g u) = t • R.cut q x) :
    ∃ y : M, t • R.cut q y = R.cut q (eval g u) ∧
      ∀ W : Ultra A, W.holds q → R.proj g s W y = 0 := by
  have hh := h.division q hq u ha t x he
  clear he
  induction u using Finsupp.induction with
  | zero => exact ⟨0,by simp,fun _ _ => map_zero _⟩
  | single_add i k w hi hk ih =>
    have hs : (Finsupp.single i k + w).support = insert i w.support := by
      rw [Finsupp.support_add_eq,Finsupp.support_single _ hk,Finset.singleton_union]
      rw [Finsupp.support_single _ hk,Finset.disjoint_singleton_left]
      exact hi
    have hi' := Finsupp.notMem_support_iff.mp hi
    unfold active at ha
    rw [hs] at ha
    have hw : active s q w := fun j hj => ha _ (Finset.mem_insert_of_mem hj)
    have hd (j : J) : ∃ b : ℤ, (d j : ℤ) ∣ w j - t*b := by
      by_cases hji : j = i
      · subst j; exact ⟨0,by simp [hi']⟩
      · simpa [Finsupp.single_apply,Ne.symm hji] using hh j
    obtain ⟨y,hy,hz⟩ := ih hw hd
    obtain ⟨b,hb⟩ := hh i
    simp only [Finsupp.add_apply,Finsupp.single_eq_same,hi',add_zero] at hb
    have ha' := ha i (Finset.mem_insert_self _ _)
    have hm := h.kill ha' hb
    rw [sub_smul,sub_eq_zero,mul_smul] at hm
    refine ⟨b • g i + y,?_,fun W hW => ?_⟩
    · rw [map_add,map_zsmul,smul_add,hy,← hm,map_add,eval_one,map_add,map_zsmul]
    · obtain ⟨r,hr,hqr⟩ := ha'
      have hz' := R.proj_word g W (W.up hqr hW) (active.single hr b)
      rw [eval_one] at hz'
      rw [map_add,hz',hz W hW,zero_add]

theorem extend {i : J} (hd : 1 < d i) (hkill : (d i : ℤ) • R.cut p (g i) = 0)
    (ord : ∀ W : Ultra A, W.holds p → addOrderOf (R.proj g s W (g i)) = d i ∧
      ∀ y : R.fiber g s W, d i • y = 0) :
    Pure R g d (insert (i,p) s) := by
  constructor
  · intro j r hr
    rcases Set.mem_insert_iff.mp hr with he|ho
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact hkill
    · exact h.killed _ _ ho
  intro q hq w hw t y he
  by_cases ha : active s q w
  · exact h.division q hq w ha t y he
  have old (j : J) (hj : j ∈ w.support) (hne : j ≠ i) : ∃ r, (j,r) ∈ s ∧ q ≤ r := by
    obtain ⟨r,hr,hqr⟩ := hw j hj
    exact ⟨r,(Set.mem_insert_iff.mp hr).resolve_left (fun he => hne (Prod.mk.inj he).1),hqr⟩
  have hqp : q ≤ p := by
    by_contra hn
    refine ha fun j hj => ?_
    obtain ⟨r,hr,hqr⟩ := hw j hj
    exact ⟨r,(Set.mem_insert_iff.mp hr).resolve_left (fun he => hn (hqr.trans_eq
      (Prod.mk.inj he).2)),hqr⟩
  let v := w.erase i
  have hv : active s q v := by
    intro j hj
    rw [show v = _ from rfl,Finsupp.support_erase,Finset.mem_erase] at hj
    exact old j hj.2 hj.1
  have hsum : eval g w = eval g v + w i • g i := by
    rw [← eval_one,← map_add,Finsupp.erase_add_single]
  obtain ⟨W,hW⟩ := Ultra.through hq
  obtain ⟨ho,hk⟩ := ord W (W.up hqp hW)
  have hh : w i • R.proj g s W (g i) = t • R.proj g s W y := by
    rw [← map_zsmul] at he
    have e := R.proj_eq g s W hW he
    rw [hsum,map_add,R.proj_word g W hW hv,zero_add,map_zsmul,map_zsmul] at e
    exact e
  obtain ⟨b,hb⟩ := cyclic_coeff (by omega) ho (hk _) hh
  have hz : (w i - t*b) • R.cut q (g i) = 0 := by
    obtain ⟨c,hc⟩ := hb
    rw [hc,mul_comm,mul_smul,← R.down hqp (g i),← map_zsmul,hkill,map_zero,smul_zero]
  rw [sub_smul,sub_eq_zero,mul_smul] at hz
  rw [hsum,map_add,map_zsmul,hz] at he
  have he' : R.cut q (eval g v) = t • R.cut q (y - b • g i) := by
    rw [map_sub,map_zsmul,smul_sub,eq_sub_iff_add_eq]
    exact he
  intro j
  by_cases hji : j = i
  · subst j; exact ⟨b,hb⟩
  · simpa only [v,Finsupp.erase_apply,ite_eq_right hji] using
      h.division q hq v hv t _ he' j

end Pure
end IU.Model1636.Integral
