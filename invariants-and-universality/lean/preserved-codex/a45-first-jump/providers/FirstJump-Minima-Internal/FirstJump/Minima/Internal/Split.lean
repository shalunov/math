import FirstJump.Minima.Internal.Presentation
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
open Classical Computes RR.Internal
set_option maxHeartbeats 3400000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {o a b c d f : Fn M}
variable {x y z r m U V W : Real M} {i j k n t s w : N M}

def evenPart (r : Real M) := tape (fun i => bit r (ev i))
def oddPart (r : Real M) := tape (fun i => bit r (S (ev i)))

theorem even_bit (r : Real M) (i : N M) : bit (evenPart r) i = bit r (ev i) := by
  have h : Inside (fun i => bit r (ev i)) :=
    ((Computes.self (bitIn r)).ap (ident.add ident)).1
  rw [evenPart,h.bit_tape,bit_bool]

theorem odd_bit (r : Real M) (i : N M) : bit (oddPart r) i = bit r (S (ev i)) := by
  have h : Inside (fun i => bit r (S (ev i))) :=
    ((Computes.self (bitIn r)).ap (ident.add ident).succ).1
  rw [oddPart,h.bit_tape,bit_bool]

theorem evenD {X : Γ → Real M} (u : RV A X) : RV A (fun z => evenPart (X z)) := by
  apply FnV.tape
  let t := Num.norm (IU823FO.V.last A)
  exact bitD u.up (t.add t)

theorem oddD {X : Γ → Real M} (u : RV A X) : RV A (fun z => oddPart (X z)) := by
  apply FnV.tape
  let t := Num.norm (IU823FO.V.last A)
  exact bitD u.up (t.add t).s

@[simp] theorem even_join (x y : Real M) : evenPart (join x y) = x :=
  Real.by_bit fun i => (even_bit _ _).trans (join_spec x y i).1

@[simp] theorem odd_join (x y : Real M) : oddPart (join x y) = y :=
  Real.by_bit fun i => (odd_bit _ _).trans (join_spec x y i).2

@[simp] theorem join_parts (r : Real M) : join (evenPart r) (oddPart r) = r := by
  apply Real.by_bit
  intro i
  rcases parity i with ⟨k,rfl|rfl⟩
  · exact (join_spec _ _ k).1.trans (even_bit r k)
  exact (join_spec _ _ k).2.trans (odd_bit r k)

theorem split_agree (v : Agree x y (ev n)) :
    Agree (evenPart x) (evenPart y) n ∧ Agree (oddPart x) (oddPart y) n := by
  constructor
  · intro i l
    rw [even_bit,even_bit,v _ (trans (next _) (evlt l))]
  intro i l
  rw [odd_bit,odd_bit,v _ (evlt l)]

theorem inter_agree (a : Agree x y n) (b : Agree z r n) :
    Agree (join x z) (join y r) (ev n) := by
  have small {i : N M} (l : ev i < ev n) : i < n :=
    (total _ _).resolve_left (fun q => nlt (sum_mono q q) l)
  intro j h
  rcases parity j with ⟨i,rfl|rfl⟩
  · exact ((join_spec x z i).1.trans (a _ (small h))).trans (join_spec y r i).1.symm
  exact ((join_spec x z i).2.trans (b _ (small (trans (next _) h)))).trans
    (join_spec y r i).2.symm

theorem split_inter (h : Agree (join x z) (join y r) (ev n)) :
    Agree x y n ∧ Agree z r n := by
  simpa only [even_join,odd_join] using split_agree h

/-- Compute a prefix when every query can be answered on the same oracle. -/
def Accessible (o : Fn M) (X : N M → Real M) :=
  Computes o (fun i => bit (X (lo i)) (hi i))

variable {X Y : N M → Real M}

theorem Accessible.pre (h : Accessible o X) (v : Computes o a) :
    Accessible o (fun i => X (a i)) := by
  simpa only [Accessible,lo_cp,hi_cp] using Computes.ap h ((v.ap ident.left).pair ident.right)

theorem Accessible.cylinder (h : Accessible o X) (v : Computes o a) :
    Computes o (fun i => Cyl (X i) (a i)) :=
  Computes.tab (r:=fun i => bit (X i)) v h

theorem sampleAccess (h : Computes o a) : Accessible o (fun i => sample (a i)) :=
  samplePC (h.ap ident.left) ident.right

theorem accessSelf (x : Real M) : Accessible (bit x) (fun _ => x) :=
  (Computes.self (bitIn x)).ap ident.right

theorem Accessible.even (h : Accessible o X) : Accessible o (fun i => evenPart (X i)) := by
  apply (Computes.ap h (ident.left.pair (ident.right.add ident.right))).cong
  intro i
  rw [lo_cp,hi_cp,even_bit]
  rfl

theorem Accessible.odd (h : Accessible o X) : Accessible o (fun i => oddPart (X i)) := by
  apply (Computes.ap h (ident.left.pair (ident.right.add ident.right).succ)).cong
  intro i
  rw [lo_cp,hi_cp,odd_bit]
  rfl

theorem Accessible.weave (h : Accessible o X) (g : Accessible o Y) :
    Accessible o (fun i => join (X i) (Y i)) := by
  have v := (compDiv o).ap ident.right
  have p := ident.left.pair v.left
  apply (v.right.ifz (Computes.ap h p) (Computes.ap g p)).cong
  intro i
  simp only [lo_cp,hi_cp]
  rcases parity (hi i) with ⟨j,l|l⟩
  · rw [l,div_even,lo_cp,hi_cp,ite_eq_left rfl]
    exact (join_spec _ _ j).1.symm
  rw [l,div_odd,lo_cp,hi_cp,ite_eq_right nz]
  exact (join_spec _ _ j).2.symm

end FirstJump.Minima.Internal
