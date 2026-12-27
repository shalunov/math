import IU222AffineActions
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {b d j p q i : N M} {r s : Real M}

theorem xor_shuffle (a b c d : N M) :
    bx (bx a b) (bx c d) = bx (bx a c) (bx b d) := by
  by_cases u : a = 0 <;> by_cases v : b = 0 <;> by_cases w : c = 0 <;>
    by_cases y : d = 0 <;> simp [bx,IU823FO.bool,u,v,w,y,nz]

theorem xor_drop (a b c : N M) : bx (bx a c) (bx b c) = bx a b := by
  rw [xor_shuffle]
  have t : bx c c = 0 := by by_cases h : c = 0 <;> simp [bx,h]
  rw [t,bxc _ 0]
  exact (show bx (0 : N M) _ = _ from ite_eq_left rfl).trans (bx_norm _ _)

def diffAt (b d j i : N M) (r s : Real M) :=
  bx (bit r (site b d j i)) (bit s (site b d j i))

def modTwo (p q : N M) (v : Fn M) (i : N M) :=
  if i = p ∧ p ≠ q then bx (v i) (v q) else v i

theorem shear_difference (h : p < d) (l : q < d)
    (a : Agree r s (baseAt b d j)) (e : N M) (u : i < d) :
    diffAt b d j i (shear b d p q e r) (shear b d p q e s) =
      modTwo p q (fun t => diffAt b d j t r s) i := by
  by_cases c : i = p
  · subst i
    unfold diffAt modTwo
    rw [shear_site h,shear_site h,xor_shuffle,delta,delta,carry_move h l a,xor_drop]
    by_cases v : p = q
    · rw [ite_eq_right (fun z => z.2 v),feed,feed,ite_eq_left v,ite_eq_left v]
      have m : bx (0 : N M) 0 = 0 := by simp [bx]
      rw [m,bxc _ 0]
      exact (show bx (0 : N M) _ = _ from ite_eq_left rfl).trans (bx_norm _ _)
    rw [ite_eq_left ⟨rfl,v⟩,feed,feed,ite_eq_right v,ite_eq_right v]
  unfold diffAt modTwo
  rw [off_site u c,off_site u c,ite_eq_right (fun z => c z.1)]

theorem prefix_difference (b d j i w : N M) (r s : Real M) :
    diffAt b d j i (change b w r) (change b w s) = diffAt b d j i r s := by
  unfold diffAt change
  rw [← add_xor,← add_xor,xor_drop]

def letters (b d j : N M) (r : Real M) := tape (fun i => bit r (site b d j i))
def digitWord (b d j : N M) (r : Real M) := Cyl (letters b d j r) d

theorem lettersD {b d j : Γ → N M} {r : Γ → Real M} (a : Num A b)
    (h : Num A d) (u : Num A j) (v : RV A r) :
    RV A (fun t => letters (b t) (d t) (j t) (r t)) :=
  FnV.tape (bitD v.up (siteD a.up h.up u.up (Num.norm (V.last _))))

theorem letters_bit (b d j i : N M) (r : Real M) :
    bit (letters b d j r) i = bit r (site b d j i) := by
  have t : Inside (fun i => bit r (site b d j i)) := graph_exists
    (bitD (RV.const _) (siteD (Num.const _) (Num.const _) (Num.const _) (Num.norm (V.root _))))
  rw [letters,t.bit_tape,bit_bool]

theorem digit_eq (h : Agree r s (baseAt b d j)) :
    digitWord b d j r = digitWord b d j s ↔ Agree r s (baseAt b d (S j)) := by
  constructor
  · intro e k v
    rw [base_s] at v
    rcases split_sum _ _ _ v with t|⟨i,l,rfl⟩
    · exact h _ t
    simpa only [letters_bit,site] using cyl_agree e i l
  intro a
  apply cyl_eq
  intro i l
  rw [letters_bit,letters_bit]
  exact a _ (site_lt l _ _)

/-- A prefix and a digit displacement before and after an actual generator.
This condition compares any two points, including points off the good set. -/
theorem affine_pair (h : p < d) (l : q < d) (b e j : N M) (r s : Real M) :
    (Agree (shear b d p q e r) (shear b d p q e s) (baseAt b d j) ↔
      Agree r s (baseAt b d j)) ∧
    (Agree r s (baseAt b d j) → ∀ i, i < d →
      diffAt b d j i (shear b d p q e r) (shear b d p q e s) =
      modTwo p q (fun t => diffAt b d j t r s) i) :=
  ⟨shear_agree h l _ _ _ _ _,fun a _ u => shear_difference h l a _ u⟩

end IU222FO.Decode
