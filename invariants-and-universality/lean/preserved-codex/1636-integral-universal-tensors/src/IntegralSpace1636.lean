import IntegralStages1636

/-! Calculus of additive Boolean equivalence relations. The reduced
sequence construction iterates, with a separate eventual quantifier
at each level. -/
noncomputable section
namespace IU.Model1636.Integral
open IU1632 IU1645
open scoped Classical
variable {A M J : Type} [CompleteBooleanAlgebra A] [AddCommGroup M] {p q : A}
    {a b c : ℕ → A}

theorem late (m : ℕ) (h : ∀ n ≥ m, p ≤ a n) : p ≤ eventually a :=
  le_iSup_of_le m (le_iInf fun n => le_iInf (h n))

theorem later (ha : p ≤ eventually a) (h : ∀ n, p ⊓ a n ≤ b n) : p ≤ eventually b := by
  refine local_order fun q hq hqp => ?_
  obtain ⟨r,hr,hrq,m,hm⟩ := Hosts.pick hq (hqp.trans ha)
  exact ⟨r,hr,hrq,late m fun n hn =>
    (le_inf (hrq.trans hqp) (hm.trans (iInf₂_le n hn))).trans (h n)⟩

theorem both (ha : p ≤ eventually a) (hb : p ≤ eventually b)
    (h : ∀ n, p ⊓ a n ⊓ b n ≤ c n) : p ≤ eventually c := by
  refine local_order fun q hq hqp => ?_
  obtain ⟨r,hr,hrq,m,hm⟩ := Hosts.pick hq (hqp.trans ha)
  obtain ⟨s,hs,hsr,l,hl⟩ := Hosts.pick hr ((hrq.trans hqp).trans hb)
  exact ⟨s,hs,hsr.trans hrq,late (max m l) fun n hn =>
    (le_inf (le_inf ((hsr.trans hrq).trans hqp)
      ((hsr.trans hm).trans (iInf₂_le n (le_of_max_le_left hn))))
      (hl.trans (iInf₂_le n (le_of_max_le_right hn)))).trans (h n)⟩

structure Space (A M : Type) [CompleteBooleanAlgebra A] [AddCommGroup M] where
  eq : M → M → A
  refl : ∀ {p : A} {x}, p ≤ eq x x
  symm : ∀ {p : A} {x y}, p ≤ eq x y → p ≤ eq y x
  trans : ∀ {p : A} {x y z}, p ≤ eq x y → p ≤ eq y z → p ≤ eq x z
  add : ∀ {p : A} {x y z t}, p ≤ eq x y → p ≤ eq z t → p ≤ eq (x+z) (y+t)
  mix : ∀ {I : Type}, Index A I → (I → M) → M
  atMix : ∀ {I : Type} (a : Index A I) (f : I → M) i, a.piece i ≤ eq (mix a f) (f i)

namespace Space
variable (S : Space A M) {x y z t : M}

theorem neg (he : p ≤ S.eq x y) : p ≤ S.eq (-x) (-y) := by
  have h := S.add (S.symm he) (S.refl (x := -x-y))
  simpa only [show y + (-x-y) = -x by abel,show x + (-x-y) = -y by abel] using h

theorem sub (he : p ≤ S.eq x y) (hf : p ≤ S.eq z t) : p ≤ S.eq (x-z) (y-t) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]; exact S.add he (S.neg hf)

theorem scale (he : p ≤ S.eq x y) (k : ℤ) : p ≤ S.eq (k • x) (k • y) := by
  have hn (n : ℕ) : p ≤ S.eq (n • x) (n • y) := by
    induction n with
    | zero => simpa only [zero_smul] using S.refl (p := p) (x := 0)
    | succ n ih => rw [succ_nsmul,succ_nsmul];exact S.add ih he
  cases k with
  | ofNat n => change p ≤ S.eq ((n : ℤ) • x) ((n : ℤ) • y); rw [natCast_zsmul,natCast_zsmul];exact hn n
  | negSucc n => simpa only [Int.negSucc_eq,← Nat.cast_succ,neg_smul,natCast_zsmul] using S.neg (hn (n+1))

theorem cancel (he : p ≤ S.eq (x-y) 0) : p ≤ S.eq x y := by
  simpa only [sub_add_cancel,zero_add] using S.add he (S.refl (x := y))

theorem word {f g : J → M} {u : Word J} (h : ∀ j ∈ u.support, p ≤ S.eq (f j) (g j)) :
    p ≤ S.eq (eval f u) (eval g u) := by
  classical
  induction u using Finsupp.induction with
  | zero => rw [map_zero,map_zero];exact S.refl
  | single_add i k w hi hk ih =>
    rw [support_add_one hi hk] at h
    rw [map_add,map_add,eval_one,eval_one]
    exact S.add (S.scale (h i (Finset.mem_insert_self ..)) k)
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem vanish {f : J → M} {u : Word J} (h : ∀ j ∈ u.support, p ≤ S.eq (u j • f j) 0) :
    p ≤ S.eq (eval f u) 0 := by
  classical
  induction u using Finsupp.induction with
  | zero => rw [map_zero];exact S.refl
  | single_add i k w hi hk ih =>
    rw [support_add_one hi hk] at h
    have hh := h i (Finset.mem_insert_self ..)
    simp only [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.notMem_support_iff.mp hi,add_zero] at hh
    have hw := ih fun j hj => by
      have hne : j ≠ i := fun e => hi (e ▸ hj)
      simpa [hne] using h j (Finset.mem_insert_of_mem hj)
    rw [map_add,eval_one]
    simpa only [zero_add] using S.add hh hw

def reduced : Space A (ℕ → M) where
  eq x y := eventually fun n => S.eq (x n) (y n)
  refl := late 0 fun _ _ => S.refl
  symm := fun h => later h (fun _ => S.symm inf_le_right)
  trans := fun h g => both h g (fun _ => S.trans (inf_le_left.trans inf_le_right) inf_le_right)
  add := fun h g => both h g (fun _ => S.add (inf_le_left.trans inf_le_right) inf_le_right)
  mix a f n := S.mix a fun i => f i n
  atMix a _f i := late 0 fun _ _ => S.atMix a _ i

theorem diagonal : p ≤ S.reduced.eq (fun _ => x) (fun _ => y) ↔ p ≤ S.eq x y :=
  ⟨fun h => h.trans (iSup_le fun m => iInf₂_le m le_rfl),fun h => late 0 fun _ _ => h⟩

theorem test (r : A) (x : M) : ∃ y, r ≤ S.eq y x ∧ rᶜ ≤ S.eq y 0 := by
  let a : Index A Bool := ⟨fun b => if b then r else rᶜ,by simp [iSup_bool_eq],
    by rintro (_|_) (_|_) h <;> simp_all [disjoint_iff_inf_le]⟩
  let f := fun b : Bool => if b then x else 0
  exact ⟨S.mix a f,S.atMix a f true,S.atMix a f false⟩

end Space
end IU.Model1636.Integral
