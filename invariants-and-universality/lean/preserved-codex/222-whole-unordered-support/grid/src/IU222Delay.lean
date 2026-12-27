import IU222SwitchTotal
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Switch
set_option maxHeartbeats 8000000
variable {T L : N M → Real M → N M} {f g : Fn M} {k n b d i j p q a : N M}
    {G : M.obj} {x C E r s u v w : Real M} {P Q : Real M → Prop}
    {Y Z F : Real M → Real M}

open IU225.PackedProgram

def tint (i : N M) := hi (div2 i)
def delay (q : N M) := S (ev q)
def tap (q p i : N M) := delay q ≤ i ∧ tint i = p

theorem tintD {i : Γ → N M} (h : Num A i) : Num A (fun z => tint (i z)) :=
  ((FnV.fixed (compDiv (bit (tag (0:N M)))).1).call h).hi

theorem delayD {i : Γ → N M} (h : Num A i) : Num A (fun z => delay (i z)) := (h.add h).s

theorem tint_cases (i : N M) : tint i = 0 ∨ tint i = 1 := by
  obtain ⟨j,rfl|rfl⟩ := parity i
  · exact .inl (by rw [tint,div_even,hi_cp])
  exact .inr (by rw [tint,div_odd,hi_cp])

theorem different (q i : N M) : tint (plus (delay q) i) ≠ tint i := by
  have A (j : N M) : plus (ev q) (ev j) = ev (plus q j) := add_swap _ _ _ _
  obtain ⟨j,rfl|rfl⟩ := parity i
  · rw [delay,sp,A,tint,tint,div_even,div_odd,hi_cp,hi_cp]; exact nz
  rw [delay,sp,ps,A,← evS,tint,tint,div_even,div_odd,hi_cp,hi_cp]; exact Ne.symm nz

def lagBit (q p : N M) (r : Real M) (i : N M) :=
  if tap q p i then bx (bit r i) (bit r (IU823FO.cut i (delay q))) else bit r i
def gate (q p : N M) (r : Real M) := tape (lagBit q p r)

theorem lagD {q p i : Γ → N M} {r : Γ → Real M}
    (a : Num A q) (b : Num A p) (v : RV A r) (l : Num A i) :
    Num A (fun t => lagBit (q t) (p t) (r t) (i t)) :=
  Num.cond (show D A (fun t => tap (q t) (p t) (i t)) from ((delayD a).le l).and ((tintD l).eq b))
    ((bitD v l).bx (bitD v (l.cut (delayD a)))) (bitD v l)

theorem gateD {q p : Γ → N M} {r : Γ → Real M} (a : Num A q) (b : Num A p) (v : RV A r) :
    RV A (fun t => gate (q t) (p t) (r t)) :=
  FnV.tape (lagD a.up b.up v.up (Num.norm (V.last A)))

theorem gate_bit (q p : N M) (r : Real M) (i : N M) :
    bit (gate q p r) i = lagBit q p r i := by
  have e : Inside (lagBit q p r) :=
    graph_exists (lagD (Num.const _) (Num.const _) (RV.const _) (Num.norm (V.root _)))
  rw [gate,e.bit_tape]; unfold lagBit; split
  · exact bx_norm _ _
  exact bit_bool _ _

theorem gate_le (q p : N M) (r : Real M) : TLe (gate q p r) r := by
  let d := Computes.ident (o:=bit r)
  let v := TLe.refl r
  let z := (Tests.le (Computes.kon (delay q)) d).and
    (Tests.eq (compDiv (bit r)).right (Computes.kon p))
  have h : Computes (bit r) (lagBit q p r) := by
    apply (Computes.ifz z (v.bx (v.ap (d.cut (Computes.kon (delay q))))) v).cong
    intro i
    by_cases l : tap q p i
    · simp [lagBit,tap,tint,l.1,show hi (div2 i) = p from l.2]
    have e : ¬(delay q ≤ i ∧ hi (div2 i) = p) := l
    simp [lagBit,tap,tint,e,nz]
  exact h.bool.cong fun i => (h.1.bit_tape i).symm

end Switch
end IU222FO.Decode
