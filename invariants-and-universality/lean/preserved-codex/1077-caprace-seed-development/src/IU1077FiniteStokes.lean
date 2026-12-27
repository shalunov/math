import IU1077FreeCochains
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
namespace Straight

open Route

def integral (c : Form) : {u v : V} → Route u v → E → ℤ
  | _,_,.stay _,_ | _,_,.change _ _,_ => 0
  | _,_,.go e,g => c (panel e g)
  | _,_,.back e,g => -c (panel e g)
  | _,_,.join p q,g => integral c p g + integral c q (g * weight p)

theorem edge_shift (g : E) (e : Edge) (u : e.K) : panel e (g*u.val) = panel e g :=
  Eq.symm (panel_eq.mpr (by rw [inv_mul_cancel_left]; exact u.property))

theorem finite_stokes {u v} {p q : Route u v} (h : Hom p q) (g : E) :
    ∃ F : Tiles, ∀ c : Form, (∀ t ∈ F, curl c t = 0) → integral c p g = integral c q g := by
  induction h generalizing g with
  | symm _ ih =>
    obtain ⟨F,hF⟩ := ih g
    exact ⟨F,fun c hc => (hF c hc).symm⟩
  | trans _ _ ih ik =>
    obtain ⟨F,hF⟩ := ih g
    obtain ⟨K,hK⟩ := ik g
    exact ⟨F ∪ K,fun c hc => (hF c (fun t ht => hc t (Finset.mem_union_left _ ht))).trans
      (hK c (fun t ht => hc t (Finset.mem_union_right _ ht)))⟩
  | @comp _ _ _ p _ _ _ hp _ ih ik =>
    obtain ⟨F,hF⟩ := ih g
    obtain ⟨K,hK⟩ := ik (g*weight p)
    refine ⟨F ∪ K,fun c hc => ?_⟩
    rw [integral,integral,← hp.weight_eq]
    exact congrArg₂ (·+·) (hF c (fun t ht => hc t (Finset.mem_union_left _ ht)))
      (hK c (fun t ht => hc t (Finset.mem_union_right _ ht)))
  | triangle i =>
    refine ⟨{(g,i)},fun c hc => ?_⟩
    simpa only [integral,weight,mul_one] using sub_eq_zero.mp (hc (g,i) (by simp))
  | slide e u =>
    refine ⟨∅,fun c _ => ?_⟩
    change 0 + c (panel e (g*u.val)) = c (panel e g) + 0
    rw [edge_shift,zero_add,add_zero]
  | refl | identity | product | assoc | left | right | out | ret =>
    exact ⟨∅,fun c _ => by simp [integral,weight,mul_assoc,add_assoc]⟩

def Periodic (x : E) (c : Form) := ∀ e g, c (panel e (x*g)) = c (panel e g)

theorem shift_integral {x c} (hc : Periodic x c) {u v} (p : Route u v) (g) :
    integral c p (x*g) = integral c p g := by
  induction p generalizing g with
  | stay | change => rfl
  | go | back => simp only [integral,hc _ _]
  | join p q ih ik => rw [integral,integral,ih,mul_assoc,ik]

def repeatRoute {u} (p : Route u u) : ℕ → Route u u
  | 0 => stay u
  | n+1 => p ⬝ repeatRoute p n

theorem repeat_weight {u} (p : Route u u) (n) : weight (repeatRoute p n) = weight p ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [repeatRoute,weight,ih,pow_succ']

theorem repeat_integral {u} (p : Route u u) {c} (hc : Periodic (weight p) c) (n) :
    integral c (repeatRoute p n) 1 = n * integral c p 1 := by
  induction n with
  | zero => simp [repeatRoute,integral]
  | succ n ih =>
    have hs := shift_integral hc (repeatRoute p n) 1
    rw [mul_one] at hs
    rw [repeatRoute,integral,one_mul,hs,ih,Nat.cast_succ]
    ring

theorem torsion_chain {x : E} (h : IsOfFinOrder x) {u} (p : Route u u) (hp : weight p = x) :
    ∃ F : Tiles, ∀ c : Form, Periodic x c → (∀ t ∈ F, curl c t = 0) → integral c p 1 = 0 := by
  have hw : Hom (repeatRoute p (orderOf x)) (stay u) :=
    equivalence.mpr (by rw [repeat_weight,hp,pow_orderOf_eq_one]; rfl)
  obtain ⟨F,hF⟩ := finite_stokes hw 1
  refine ⟨F,fun c hc ha => ?_⟩
  have he := hF c ha
  rw [repeat_integral p (by rwa [hp]),integral] at he
  exact (mul_eq_zero.mp he).resolve_left (Int.natCast_ne_zero.mpr h.orderOf_pos.ne')
end Straight

end
end IU1077.Cap.Development
