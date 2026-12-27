import ArithmeticModel1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators


variable {U P A₁ I δ Z e o : S.{u}} {α : Type (u+2)} [AddCommGroup α]
    {μ : AddGroupNorm α}

variable (p : Evaluation V N U P e A₁ I Z δ μ)

def gap (a b : S.{u}) := μ (p.val a - p.val b)

theorem nonneg (a b : S.{u}) : 0 ≤ gap p a b := by
  have t := map_add_le_add μ (p.val a - p.val b) (-(p.val a - p.val b))
  rw [add_neg_cancel,map_zero,map_neg_eq_map] at t
  unfold gap
  linarith

theorem selfGap (a : S.{u}) : gap p a a = 0 := by rw [gap,sub_self,map_zero]

theorem gapSwap (a b : S.{u}) : gap p a b = gap p b a := by
  unfold gap
  rw [← neg_sub, map_neg_eq_map]

theorem gapPos (ha : a ∈ U) (hb : b ∈ U) (ne : ¬a.Equiv b) : 0 < gap p a b :=
  lt_of_le_of_ne (nonneg p _ _) fun h => ne ((p.same _ ha _ hb).mpr
    (sub_eq_zero.mp (μ.eq_zero_of_map_eq_zero' _ h.symm)))

theorem gapTriangle (a b d : S.{u}) : gap p a d ≤ gap p a b + gap p b d := by
  unfold gap
  simpa only [sub_add_sub_cancel] using map_add_le_add μ (p.val a - p.val b) (p.val b - p.val d)

include p in
theorem sumTyped (u : pairSet (pairSet a b) d ∈ A₁) : a ∈ U ∧ b ∈ U ∧ d ∈ U := by
  obtain ⟨x,y⟩ := typed p.sum u
  exact ⟨((prodPair p.pairs).mp x).1,((prodPair p.pairs).mp x).2,y⟩

theorem sumIff (ha : a ∈ U) (hb : b ∈ U) (hd : d ∈ U) :
    pairSet (pairSet a b) d ∈ A₁ ↔ p.val d = p.val a + p.val b := by
  obtain ⟨t,ht,h⟩ := (p.sum.2 _ ((prodPair p.pairs).mpr ⟨ha,hb⟩)).1
  refine ⟨p.addition _ _ _,fun q => ?_⟩
  have e := (p.same _ hd _ ht).mpr (q.trans (p.addition _ _ _ h).symm)
  exact (PSet.Mem.congr_left (pairSet_congr (.refl _) e)).mpr h

include p in
theorem distTyped (h : below δ Z a b t) : a ∈ U ∧ b ∈ U := by
  obtain ⟨_,_,h,_⟩ := h
  exact (prodPair p.pairs).mp (typed p.fn h).1

theorem readsBelow (ha : a ∈ U) (hb : b ∈ U) (n k : ℕ) :
    below δ Z a b (rad N n k) ↔ gap p a b < dyad n k := by
  obtain ⟨t,ht,h⟩ := (p.fn.2 _ ((prodPair p.pairs).mpr ⟨ha,hb⟩)).1
  exact ⟨fun ⟨_,_,e,b⟩ => ((p.compare _ _ _ e).test _ _).mp b,
    fun l => ⟨_,ht,h,((p.compare _ _ _ h).test _ _).mpr l⟩⟩

theorem sameDistance {x y : S.{u}} (hx : x ∈ U) (hy : y ∈ U)
    (r : pairSet (pairSet a b) d ∈ δ) (eq : gap p x y = gap p a b) :
    pairSet (pairSet x y) d ∈ δ := by
  obtain ⟨t,_,h⟩ := (p.fn.2 _ ((prodPair p.pairs).mpr ⟨hx,hy⟩)).1
  have w : Strict N t (gap p x y) := p.compare _ _ _ h
  rw [eq] at w
  exact (PSet.Mem.congr_left (pairSet_congr (.refl _) (w.eq (p.compare _ _ _ r)))).mp h

end IU1795.Ordinary.Fourth
end
