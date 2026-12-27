import NTNSlide
import NTNOriginal

/-! Exact positions of the individual-letter patterns in both schedules. -/
noncomputable section
open Function Equiv
namespace ToralAbC.Nested.Sizes
open Symbolic Feldman Window Slide
variable (S : Sizes) (h : (2*S.K)^2 = S.B) {p : ℕ}

def probe (p : ℕ) (b : Bool) (z : S.Row) (x : ℕ) :=
  if hx : x < S.nextLength p then (S.common h p b z ⟨x,hx⟩).2.val else 0

def firstTime (p : ℕ) (child : Bool) := if child then p else p^2

abbrev startJ : Fin S.J := ⟨0,S.Jpos⟩
abbrev a₀ : Fin (4*S.X) := ⟨0,Nat.mul_pos (by decide) S.Xpos⟩
abbrev a₁ : Fin (4*S.X) := ⟨1,by have := S.Xpos;omega⟩
def beginRank (z : S.Row) (i : Fin (4*S.X)) :=
  S.fineRank 0 z.1 (S.edgeTag h z) S.startJ 0 i

def Covers (p : ℕ) (child : Bool) (z : S.Row) (x : ℕ) :=
  let t := firstTime p child
  ∀ w, let r := S.beginRank h w S.a₀
  ∃ (A t' : ℕ) (q : Fin S.N),
    A ≤ x ∧ x < A+span S.old S.N t' ∧
    At S.old t' q (S.probe h p child z) A ∧ t ≤ t' ∧
    (q.val ≤ r.val → t' = t) ∧ (q = r → A = 0)

theorem locate_band {t : ℕ} {child : Bool} {z : S.Row} {v : Fin 2}
    {y : Fin S.B} {j : Fin S.J} {b : Fin 2} {A : ℕ} (e : S.time t → S.pos p)
    (hv : ∀ i, (e i).val = A+i.val)
    (he : ∀ i, S.common h p child z (e i) = S.band v z.1 y j b i)
    (k : Fin (4*S.X)) :
    At S.old t (S.fineRank v z.1 y j b k) (S.probe h p child z) (A+S.Y*t*k.val) := by
  intro i hi
  let x : Fin (S.Y*t) := ⟨i,hi⟩
  let a := (S.splitTime t).symm (k,x)
  have ha : (e a).val = A+S.Y*t*k.val+i := by
    rw [hv]
    change A+(finProdFinEquiv (k,x)).val = _
    rw [finProdFinEquiv_apply_val];unfold x;simp only;omega
  rw [← ha,probe,dite_eq_left (e a).isLt,Fin.eta,he,band,lower]
  simp only [a,Equiv.apply_symm_apply]
  exact formula _ x

theorem in_band {t : ℕ} {child : Bool} {z : S.Row} {v : Fin 2}
    {y : Fin S.B} {j : Fin S.J} {b : Fin 2} {A : ℕ} (e : S.time t → S.pos p)
    (hv : ∀ i, (e i).val = A+i.val)
    (he : ∀ i, S.common h p child z (e i) = S.band v z.1 y j b i)
    (ht : firstTime p child ≤ t)
    (ht' : v = 0 → t = firstTime p child)
    (hA : v = 0 → j = S.startJ → b = 0 → A = 0)
    (i : S.time t) : S.Covers h p child z (e i).val := by
  obtain ⟨⟨k,x⟩,rfl⟩ := (S.splitTime t).symm.surjective i
  let q := S.fineRank v z.1 y j b k
  intro w
  refine ⟨A+S.Y*t*k.val,t,q,?_,?_,S.locate_band h e hv he k,ht,?_,?_⟩
  · rw [hv]
    change _ ≤ A+(finProdFinEquiv (k,x)).val
    simp only [finProdFinEquiv_apply_val];omega
  · rw [hv]
    change A+(finProdFinEquiv (k,x)).val < _+S.Y*t
    simp only [finProdFinEquiv_apply_val];omega
  · intro hq
    apply ht'
    let C := (2*S.K*S.B)*(S.J*(2*(4*S.X)))
    have aux (v : Fin 2) (m : Fin C) (l : Fin C)
        (hle : (finProdFinEquiv (v,m)).val ≤ (finProdFinEquiv ((0 : Fin 2),l)).val) : v = 0 := by
      fin_cases v
      · rfl
      · simp only [finProdFinEquiv_apply_val,Fin.val_zero,mul_one,mul_zero,add_zero] at hle
        omega
    exact aux v _ _ hq
  · intro hq
    obtain ⟨hv',_,hj,hb,hk⟩ := S.fine_fresh hq
    rw [hA hv' hj hb,hk]; simp

theorem covers (hp : 2 ≤ p) (child : Bool) (z : S.Row) (x : S.pos p) :
    S.Covers h p child z x.val := by
  cases child
  · let e := finCongr (congrArg (S.J * ·) (S.equalWidth p))
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨⟨j,w⟩,rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨b,i⟩,rfl⟩ := finProdFinEquiv.surjective w
    refine S.in_band h (z := z) (p := p) (child := false) (v := 0) (y := S.edgeTag h z)
      (j := j) (b := b) (A := S.plainWidth p*j.val+S.L*p^2*b.val)
      (fun i => e (finProdFinEquiv (j,finProdFinEquiv (b,i)))) ?_ ?_ le_rfl
        (fun _ => rfl) ?_ i
    · intro i; simp only [e,finCongr_apply,Fin.val_cast,finProdFinEquiv_apply_val];omega
    · intro i; simp only [common,Bool.false_eq_true,ite_false,sibling,e,finCongr_apply,
        Fin.cast_cast,Fin.cast_refl,id_eq,stay_at]
    · rintro _ rfl rfl; simp
  · obtain ⟨j,w,rfl⟩ := exhaust x
    rcases w with w|⟨b,w⟩|w
    · refine S.in_band h (z := z) (p := p) (child := true) (v := 0) (y := S.edgeTag h z)
        (j := j) (b := 0) (A := width p S.L*j.val)
        (fun i => place j (.inl i)) ?_ ?_ le_rfl (fun _ => rfl) ?_ w
      · intro i;simp [place,pack,add_comm]
      · intro i;exact S.weave_at _ _ _ _ (.inl i)
      · rintro _ rfl _;simp
    · refine S.in_band h (z := z) (p := p) (child := true) (v := 1) (y := S.core h z)
        (j := j) (b := b) (t := p^2-p) (A := width p S.L*j.val+edge p S.L+inner p S.L*b.val)
        (fun i => place j (.inr (.inl (b,i)))) ?_ ?_ ?_ (by simp) (by simp) w
      · intro i;simp [place,pack,finProdFinEquiv_apply_val];omega
      · intro i;exact S.weave_at _ _ _ _ (.inr (.inl (b,i)))
      · change p ≤ p^2-p;have : 2*p ≤ p^2 := by nlinarith
        omega
    · refine S.in_band h (z := z) (p := p) (child := true) (v := 0) (y := S.edgeTag h z)
        (j := j) (b := 1) (A := width p S.L*j.val+edge p S.L+2*inner p S.L)
        (fun i => place j (.inr (.inr i))) ?_ ?_ le_rfl (fun _ => rfl) (by simp) w
      · intro i;simp [place,pack,finProdFinEquiv_apply_val];omega
      · intro i;exact S.weave_at _ _ _ _ (.inr (.inr i))

end ToralAbC.Nested.Sizes
