import PlayPins824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410
namespace Brief824.Game
open Indexed UnionCode Approx Syntax
universe u v
variable {M : Sets.{u}} {N : Sets.{v}} (h : ZF M)

theorem answer_in (W E : M.obj) (side a : Bool) : RelIn M (answer h W E side a) := by
  let b := if a then M.one else M.empty
  let d := if side then M.one else M.empty
  have c : b = M.one ↔ a = true := by cases a <;> simp [b,h.zero_ne_one]
  have e : d = M.one ↔ side = true := by cases side <;> simp [d,h.zero_ne_one]
  -- w',k,v,n,j,i,t,omega,W,E,d,b,one
  let q := someQ (someQ (someQ (someQ (both (Syntax.index 7 3 2 5)
    (both (equiv (.mem 3 9) (.eq 10 12))
      (both (equiv (cell 8 2 3) (.eq 11 12))
        (both (leadF 8 3 1 2) (both (Syntax.index 7 3 1 0) (Syntax.index 7 12 0 4)))))))))
  refine rel_by h _ q (push M.omega (push W (push E (push d (push b fun _ => M.one))))) ?_
  intro i j t
  unfold q
  simp only [some_ok,both_ok,equiv_ok,eq_ok,mem_ok,cell_ok _ h,lead_ok h _,push,c,e]
  constructor
  · rintro ⟨n,v,k,l,u,m,z,g,y,x⟩
    rw [index_ok h _ _ _ _ _ rfl] at u y x
    let n' : O M := ⟨n,u.1⟩
    let v' : O M := ⟨v,u.2.1⟩
    let k' : O M := ⟨k,y.2.1⟩
    have p : l = (pair h n' k').val := Address.index_unique h y (Indexed.index h n' k')
    change idx M M.one l j.val at x
    rw [p] at x
    exact ⟨n',v',Subtype.ext (Address.index_unique h u (Indexed.index h n' v')),m,z,
      k',g,Subtype.ext (Address.index_unique h x (Indexed.index h (one h) (pair h n' k')))⟩
  · rintro ⟨n,v,rfl,m,z,k,g,rfl⟩
    refine ⟨n.val,v.val,k.val,(pair h n k).val,?_,m,z,g,?_,?_⟩ <;>
      rw [index_ok h _ _ _ _ _ rfl]
    · exact Indexed.index h n v
    · exact Indexed.index h n k
    · exact Indexed.index h (one h) (pair h n k)

theorem pins_in (W E : M.obj) (side a : Bool) : RelIn M (pins h W E side a) :=
  Indexed.union h (constant_in h side a) (Indexed.union h (port_in h _ _ (bit_in h W a))
    (port_in h _ _ (answer_in h W E side a)))

open Bad
variable (j : Inner N M)
theorem row_up : Layer.agrees j (row j.inside) (row j.outside) := by
  intro i k
  constructor
  · rintro ⟨v,e⟩
    obtain ⟨t,rfl⟩ := onto j v
    rw [Bad.address,same_number] at e
    exact ⟨t,e⟩
  · rintro ⟨t,rfl⟩
    exact ⟨up j t,(Bad.address ..).symm⟩

theorem bit_up (W : N.obj) (a : Bool) :
    Layer.agrees j (bit j.inside W a) (bit j.outside (j.i W) a) := by
  intro w i
  obtain ⟨n,v,rfl⟩ := decompose j.inside w
  rw [← Bad.address,bit_pair,bit_pair,same_number]
  exact and_congr (or_congr (j.mem ..) Iff.rfl) (iff_congr (j.at_pair ..) Iff.rfl)

theorem ans_up (W E : N.obj) (side a : Bool) :
    Layer.agrees j (answer j.inside W E side a) (answer j.outside (j.i W) (j.i E) side a) := by
  intro w i
  obtain ⟨n,v,rfl⟩ := decompose j.inside w
  rw [← Bad.address,ans_pair,ans_pair]
  refine and_congr (iff_congr (j.mem ..) Iff.rfl)
    (and_congr (iff_congr (j.at_pair ..) Iff.rfl) ?_)
  have u : ∀ k, slot j.outside (up j n) (up j k) = up j (slot j.inside n k) := by
    intro k
    rw [slot,slot,(starts j).2.1,Bad.address,Bad.address]
  constructor
  · rintro ⟨k,l,q⟩
    obtain ⟨t,rfl⟩ := onto j k
    rw [u,same_number] at q
    exact ⟨t,(lead_up j ..).mp l,q⟩
  · rintro ⟨k,l,rfl⟩
    exact ⟨up j k,(lead_up j ..).mpr l,(u _).symm⟩

theorem port_agrees (a b : O N) {P : Wire N} {Q : Wire M} (u : Layer.agrees j P Q) :
    Layer.agrees j (fun i k => ∃ x, k = port j.inside a b x ∧ P i x)
      (fun i k => ∃ x, k = port j.outside (up j a) (up j b) x ∧ Q i x) := by
  intro i k
  constructor
  · rintro ⟨x,e,g⟩
    obtain ⟨y,rfl⟩ := onto j x
    rw [port_up,same_number] at e
    exact ⟨y,e,(u _ _).mp g⟩
  · rintro ⟨x,rfl,g⟩
    exact ⟨_,(port_up ..).symm,(u _ _).mpr g⟩

theorem pins_up (W E : N.obj) (side a : Bool) :
    Layer.agrees j (pins j.inside W E side a)
      (pins j.outside (j.i W) (j.i E) side a) := by
  intro i k
  obtain ⟨z,o,t⟩ := starts j
  unfold pins
  rw [z,o,t]
  refine or_congr ?_ (or_congr (port_agrees j _ _ (bit_up j W a) i k)
    (port_agrees j _ _ (ans_up j W E side a) i k))
  simp only [constant,z,o,t,port_up,same_number]
end Brief824.Game
