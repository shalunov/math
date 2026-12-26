import IU221Average
open IU16410 IU823FO IU821FO IU222FO
noncomputable section
namespace IU221FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}
variable {I e a Y F H : M.obj}


def addBits (x y : Real M) := tape (fun i => if bit x i = bit y i then 0 else 1)
def clip (n : N M) (x : Real M) := tape (fun i => if i < n then bit x i else 0)

theorem addD : MapD M addBits := by
  intro Γ A x y u v
  unfold addBits; apply FnV.tape
  let i := Num.norm (V.last A)
  exact Num.cond ((bitD u.up i).eq (bitD v.up i)) (Num.const _) (Num.const _)

theorem clipD (u : Num A i) (v : RV A x) : RV A (fun t => clip (i t) (x t)) := by
  unfold clip; apply FnV.tape
  let i := Num.norm (V.last A)
  exact Num.cond (i.lt u.up) (bitD v.up i) (Num.const _)

theorem add_bit (x y : Real M) (i : N M) :
    bit (addBits x y) i = if bit x i = bit y i then 0 else 1 := by
  have h : Inside (fun i => if bit x i = bit y i then 0 else 1) := graph_exists (by jl)
  rw [addBits,h.bit_tape]
  split <;> simp

theorem clip_bit (n : N M) (x : Real M) (i : N M) :
    bit (clip n x) i = if i < n then bit x i else 0 := by
  have h : Inside (fun i => if i < n then bit x i else 0) := graph_exists (by jl)
  rw [clip,h.bit_tape]
  split <;> simp

theorem cancel_bit (x y : Real M) (i : N M) : bit (addBits (addBits x y) y) i = bit x i := by
  rw [add_bit,add_bit]
  rcases bit_cases x i with a|a <;> rcases bit_cases y i with b|b <;>
    simp [a,b,nz,Ne.symm nz]

theorem cancel_add (x y : Real M) : addBits (addBits x y) y = x :=
  Real.by_bit (cancel_bit x y)

theorem zero_bit {x y : Real M} {i : N M} (h : bit y i = 0) :
    bit (addBits x y) i = bit x i := by
  rw [add_bit,h]
  rcases bit_cases x i with q|q <;> simp [q,nz]

variable {s t r z : Real M} {n : N M}

theorem add_move (h : Agree s t n) (q : Agree r z n) :
    Agree (addBits s r) (addBits t z) n := by
  intro i l
  rw [add_bit,add_bit,h i l,q i l]

theorem add_cancel (h : Agree (addBits s r) (addBits t z) n) (q : Agree r z n) :
    Agree s t n := by
  have u := add_move h q
  rwa [cancel_add,cancel_add] at u

theorem clip_move (k : N M) (h : Agree s t n) : Agree (clip k s) (clip k t) n := by
  intro i l
  rw [clip_bit,clip_bit,h i l]

theorem clip_agree (k : N M) (s : Real M) : Agree s (clip k s) k :=
  fun i l => by rw [clip_bit,ite_eq_left l]

theorem add_tail (x y : Real M) (k : N M) : RowTail (addBits x (clip k y)) x :=
  fun i => ⟨k,fun j l => zero_bit (by rw [clip_bit,ite_eq_right (nlt (ll l (cpR i j)))])⟩

theorem rev {s t : Real M} (h : Agree s t n) : Agree t s n :=
  fun i a => (h i a).symm

theorem size_translate {P : Real M → Prop} (d : Region M P) (n : N M) (y : Real M) :
    size P n ≤ size (fun x => P (addBits x y)) n := by
  have t : Region M (fun x => P (addBits x y)) := fun x => d (addD x (RV.const _))
  apply (size_card d n).le (size_card t n) (f:=fun w => Cyl (addBits (unword w) y) n)
    (graph_exists (cylD (addD (unwordD (Num.norm (V.root _))) (RV.const _)) (Num.const _)))
  · rintro _ ⟨x,rfl,hx⟩
    exact ⟨addBits x y,cyl_eq (add_move (rev (agreeCyl (unword_cyl _))) (fun _ _ => rfl)),
      by simpa only [cancel_add] using hx⟩
  · intro w v a b e
    exact lev_agree (hitLevel a) (hitLevel b) (add_cancel (cyl_agree e) (fun _ _ => rfl))

theorem size_translate_le {P : Real M → Prop} (d : Region M P) (n : N M) (y : Real M) :
    size (fun x => P (addBits x y)) n ≤ size P n := by
  have q := size_translate (P:=fun x => P (addBits x y))
    (fun v => d (addD v (RV.const _))) n y
  simpa only [cancel_add] using q

end IU221FO
