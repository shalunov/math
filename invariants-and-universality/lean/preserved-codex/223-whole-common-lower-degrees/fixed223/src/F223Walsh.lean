import F223Weights
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Fixed
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}
open IU821FO IU222FO.Dyadic IU222FO.Decode IU222FO.CertifiedRecoding
variable {X Y' E' : N M → Prop} {i' j' a₀ b₀ l t₀ s : N M} {f g p q : Fn M}
variable {i₀ j₀ w₀ : N M} {P R : Real M → Prop}

def dot (n w : N M) (x : Real M) (i : N M) := On n w i ∧ bit x i = 1
def even (j : N M) := hi (div2 j) = 0
def sign (n w : N M) (x : Real M) := even (count (dot n w x))

theorem dotD {i j : Γ → N M} {r : Γ → Real M} (n : N M) (a : Num A j)
    (g : RV A r) (b : Num A i) : D A (fun t => dot n (j t) (r t) (i t)) :=
  (onD n a b).and ((bitD g b).eq (Num.const _))

theorem signD {i : Γ → N M} {r : Γ → Real M} (n : N M) (a : Num A i) (g : RV A r) :
    D A (fun t => sign n (i t) (r t)) :=
  (((FnV.fixed (compDiv (fun _ : N M => 0)).1).call
    (countD (P:=fun t => dot n (i t) (r t))
      (dotD n a.up g.up (Num.norm (V.last _))))).hi.eq (Num.const _))

theorem dot_card (n w : N M) (x : Real M) :
    IU821FO.Card (dot n w x) (count (dot n w x)) :=
  counted (dotD n (Num.const _) (RV.const _)) ⟨n,fun _ e => e.1.1⟩

theorem even_s (j : N M) : even (S j) ↔ ¬even j := by
  obtain ⟨i,rfl|rfl⟩ := parity j
  · simp only [even,div_odd,div_even,hi_cp,nz,not_true_eq_false]
  rw [←evS]
  simp only [even,div_even,div_odd,hi_cp,nz,not_false_eq_true]

theorem sign_swap (n w b : N M) : sign n w (unword b) ↔ sign n b (unword w) := by
  have c : dot n w (unword b) = dot n b (unword w) := by
    funext i
    exact propext ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  rw [sign,sign,c]

theorem sign_agree (h : Agree x y n) (w : N M) : sign n w x ↔ sign n w y := by
  have c : dot n w x = dot n w y := by
    funext i
    exact propext ⟨fun v => ⟨v.1,(h i v.1.1).symm.trans v.2⟩,fun v => ⟨v.1,(h i v.1.1).trans v.2⟩⟩
  rw [sign,sign,c]

theorem change_sign (u : ∀ j, j ≠ i₀ → (dot n w x j ↔ dot n b y j))
    (h : dot n w x i₀) (g : ¬dot n b y i₀) : sign n w x ↔ ¬sign n b y := by
  have a : IU821FO.Card (dot n w x) (S (count (dot n b y))) := by
    apply (dot_card _ _ _).insert g
    intro j
    by_cases t : j = i₀
    · exact ⟨fun _ => .inr t,fun _ => t.symm ▸ h⟩
    exact (u j t).trans (or_iff_left t).symm
  rw [sign,sign,a.value,even_s]

def singleBit (i : N M) := tape (fun j => if j = i then 1 else 0)
def twist (n i w : N M) := Cyl (addBits (unword w) (singleBit i)) n

theorem singleBit_bit (i j : N M) : bit (singleBit i) j = if j = i then 1 else 0 := by
  have h : Inside (fun j => if j = i then (1:N M) else 0) := graph_exists (by fd)
  rw [singleBit,h.bit_tape]
  split <;> simp

theorem twist_in (n i : N M) : Inside (twist n i) :=
  graph_exists (cylD (addD (unwordD (Num.norm (V.root M))) (RV.const _)) (Num.const _))

theorem twist_inj (a : Level n w) (b' : Level n b) (e : twist n i₀ w = twist n i₀ b) : w = b :=
  lev_agree a b' (add_cancel (cyl_agree e) (fun _ _ => rfl))

theorem twist_bit (a : j₀ < n) (w i : N M) :
    bit (unword (twist n i w)) j₀ = if bit (unword w) j₀ = (if j₀ = i then 1 else 0) then 0 else 1 := by
  rw [twist,←agreeCyl (unword_cyl _) _ a,add_bit,singleBit_bit]

theorem twist_away (a : j₀ < n) (e : j₀ ≠ i₀) (w : N M) :
    bit (unword (twist n i₀ w)) j₀ = bit (unword w) j₀ := by
  rw [twist,←agreeCyl (unword_cyl _) _ a]
  exact zero_bit (by rw [singleBit_bit,ite_eq_right e])

theorem twist_sign (h : i₀ < n) (w : N M) (k : bit x i₀ = 1) :
    sign n (twist n i₀ w) x ↔ ¬sign n w x := by
  have e : ∀ j, j ≠ i₀ → (dot n (twist n i₀ w) x j ↔ dot n w x j) := by
    intro j g
    by_cases t : j < n
    · simp only [dot,On,twist_away t g]
    simp only [dot,On,t,false_and]
  by_cases z : bit (unword w) i₀ = 1
  · have f := change_sign (fun i t => (e i t).symm) ⟨⟨h,z⟩,k⟩
      (fun p => nz (p.1.2.symm.trans (by simp only [twist_bit h,z,ite_true])))
    exact ⟨fun p q => f.mp q p,fun p => not_not.mp (fun v => p (f.mpr v))⟩
  exact change_sign e ⟨⟨h,by simp only [twist_bit h,ite_true,ite_eq_right z]⟩,k⟩ (fun p => z p.1.2)

theorem twist_zero (w : N M) (k : bit x i₀ = 0) :
    sign n (twist n i₀ w) x ↔ sign n w x := by
  have u (j t) (e : dot n t x j) : j ≠ i₀ := fun z => nz (e.2.symm.trans (z.symm ▸ k))
  have r : dot n (twist n i₀ w) x = dot n w x := by
    funext j
    exact propext ⟨fun e => ⟨⟨e.1.1,(twist_away e.1.1 (u j _ e) w).symm.trans e.1.2⟩,e.2⟩,
      fun e => ⟨⟨e.1.1,(twist_away e.1.1 (u j _ e) w).trans e.1.2⟩,e.2⟩⟩
  rw [sign,sign,r]

end IU223FO.Fixed
