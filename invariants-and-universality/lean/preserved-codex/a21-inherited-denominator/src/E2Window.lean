import NTNNestedFamily

/-! Integer counts for the actual pack and Q4 cut. The birth and nonbirth
schedules have the same width, even when there are inherited odd factors. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested.Budget
open Window

variable {r L J : ℕ}

def margins (r J k : ℕ) := Nat.card {i : Fin k // ¬central r J k i.val}

def localEdges (r L : ℕ) :
    (Fin (L*r) ⊕ Fin (L*r)) ≃ {i : Pieces r L // ¬within i} where
  toFun
    | .inl i => ⟨.inl i,fun he => he⟩
    | .inr i => ⟨.inr (.inr i),fun he => he⟩
  invFun
    | ⟨.inl i,_⟩ => .inl i
    | ⟨.inr (.inl _),h⟩ => False.elim (h trivial)
    | ⟨.inr (.inr i),_⟩ => .inr i
  left_inv x := by cases x <;> rfl
  right_inv := by
    rintro ⟨i|i|i,h⟩
    · rfl
    · exact (h trivial).elim
    · rfl

def outside (J : ℕ) (hr : 0 < r) (hl : 0 < L) :
    (Fin J × (Fin (L*r) ⊕ Fin (L*r))) ≃
    {i : Fin (J*width r L) // ¬central r J (J*width r L) i.val} := by
  let f := fun x : Fin J × (Fin (L*r) ⊕ Fin (L*r)) =>
    (⟨place x.1 (localEdges r L x.2).val,
      fun h => (localEdges r L x.2).property ((central_place hr hl _ _).mp h)⟩ :
      {i : Fin (J*width r L) // ¬central r J (J*width r L) i.val})
  apply Equiv.ofBijective f
  constructor
  · intro x y he
    have hh := congrArg (unpack J r L) (congrArg Subtype.val he)
    simp only [f,unpack_place,Prod.mk.injEq] at hh
    exact Prod.ext hh.1 ((localEdges r L).injective (Subtype.ext hh.2))
  · rintro ⟨i,hi⟩
    obtain ⟨j,x,rfl⟩ := exhaust i
    let y : {x : Pieces r L // ¬within x} :=
      ⟨x,fun h => hi ((central_place hr hl _ _).mpr h)⟩
    refine ⟨(j,(localEdges r L).symm y),Subtype.ext ?_⟩
    simp only [f,Equiv.apply_symm_apply,y]

theorem margin_count (J : ℕ) (hr : 0 < r) (hl : 0 < L) :
    margins r J (J*width r L) = J*(2*(L*r)) := by
  rw [margins,← Nat.card_congr (outside J hr hl),Nat.card_eq_fintype_card,
    Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,two_mul]

def plainPack (r L : ℕ) : Fin 2 × Fin (L*r^2) ≃ Fin (width r L) :=
  finProdFinEquiv.trans (finCongr (by rw [width_eq]; ring))

def Layout (r J L k : ℕ) :=
  k = J*width r L ∧
  2*J*r^2 ∣ k ∧
  k/(2*r*J) = L*r ∧
  k/J = 2*(L*r^2) ∧
  (∀ b i, (plainPack r L (b,i)).val = L*r^2*b.val + i.val) ∧
  (∀ i, (pack r L (.inl i)).val = i.val) ∧
  (∀ b i, (pack r L (.inr (.inl (b,i)))).val = L*r + L*(r^2-r)*b.val + i.val) ∧
  (∀ i, (pack r L (.inr (.inr i))).val = L*r + 2*(L*(r^2-r)) + i.val) ∧
  (∀ j (x : Pieces r L), central r J k (place (J := J) j x).val ↔ within x) ∧
  margins r J k = J*(2*(L*r)) ∧ margins r J k * r = k ∧
  (margins r J k : ℚ) / (k : ℚ) = 1 / (r : ℚ)

theorem layout {k : ℕ} (hj : 0 < J) (hr : 0 < r) (hl : 0 < L)
    (hk : k = J*width r L) : Layout r J L k := by
  subst k
  have hc := margin_count J hr hl
  have hm : margins r J (J*width r L)*r = J*width r L := by
    rw [hc,width_eq];ring
  refine ⟨rfl,⟨L,by rw [width_eq];ring⟩,?_,?_,?_,?_,?_,?_,central_place hr hl,hc,hm,?_⟩
  · apply Nat.div_eq_of_eq_mul_left (by positivity)
    rw [width_eq];ring
  · rw [Nat.mul_div_cancel_left _ hj,width_eq];ring
  · intro b i
    simp only [plainPack,trans_apply,finCongr_apply,Fin.val_cast,finProdFinEquiv_apply_val]
    exact add_comm _ _
  · intro i;simp [pack]
  · intro b i;simp [pack,Window.inner,edge,finProdFinEquiv_apply_val];omega
  · intro i;simp [pack,Window.inner,edge];omega
  · have hw := width_pos hr hl
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    rw [one_mul]
    exact_mod_cast hm

end ToralAbC.Nested.Budget
