import DDNativeSelected

namespace ToralAbC.Symbolic.Decoration
open ToralAbC.Nested.Descent.Shift.Paired.Native
open Function

abbrev Selection (n : Nat) (a : Angle) (c l : Nat) :=
  Fin a.q × (Fin (2^n) × Fin a.q) × Fin c × Fin (l-4) × Fin a.q

abbrev parentWidth (n : Nat) (a : Angle) (c l : Nat) :=
  a.q * Twist.blocks n a.q * c * l * a.q

theorem selected_next' {n : Nat} (a : Angle) (h : Fin (2^n)) (i : Fin a.q) :
    2 * (finProdFinEquiv (h,i)).val + 1 < Twist.blocks n a.q := by
  rw [finProdFinEquiv_apply_val,Nat.add_comm i.val,Nat.mul_comm a.q h.val]
  exact selected_next n a h i

def selectionTick {n : Nat} {a : Angle} {c l : Nat} (hl : 8 ≤ l)
    (x : Selection n a c l) : Fin (parentWidth n a c l) := by
  rcases x with ⟨m,⟨h,i⟩,z,k,r⟩
  refine ⟨tick (Twist.blocks n a.q) c l a.q m.val
    (2*(finProdFinEquiv (h,i)).val) z.val (k.val+2) r.val, ?_⟩
  have hd := selected_next' a h i
  have hk := k.isLt
  exact tick_bound m.isLt (by omega) z.isLt (by omega) r.isLt

theorem selectionTick_injective {n : Nat} {a : Angle} {c l : Nat} (hl : 8 ≤ l) :
    Injective (selectionTick (n:=n) (a:=a) (c:=c) hl) := by
  rintro ⟨m,⟨h,i⟩,z,k,r⟩ ⟨m',⟨h',i'⟩,z',k',r'⟩ he
  have e := congrArg Fin.val he
  dsimp [selectionTick] at e
  have hd := selected_next' a h i
  have hd' := selected_next' a h' i'
  have hk := k.isLt
  have hk' := k'.isLt
  obtain ⟨hm,hh,hz,hkk,hr⟩ :=
    tick_eq (by omega) (by omega) z.isLt z'.isLt (by omega) (by omega)
      r.isLt r'.isLt e
  have hh' : (h,i) = (h',i') := finProdFinEquiv.injective (Fin.ext (by omega))
  have hkk' : k = k' := Fin.ext (by omega)
  have hm' : m = m' := Fin.ext hm
  have hz' : z = z' := Fin.ext hz
  have hr' : r = r' := Fin.ext hr
  have hi : h = h' := congrArg Prod.fst hh'
  have hi' : i = i' := congrArg Prod.snd hh'
  subst_vars
  rfl

theorem selection_card {n : Nat} {a : Angle} {c l : Nat} (hl : 8 ≤ l) :
    parentWidth n a c l ≤ 8 * Fintype.card (Selection n a c l) := by
  have h := count_protected_actual n c a.q l hl
  convert h using 1
  simp only [Fintype.card_prod,Fintype.card_fin]
  ac_rfl

#print axioms selectionTick_injective
#print axioms selection_card
end ToralAbC.Symbolic.Decoration
