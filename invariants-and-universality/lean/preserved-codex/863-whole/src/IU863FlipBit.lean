import IU863Characters
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 4400

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels.Walsh
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {f g : Γ → M.obj}
variable {n m l : N M}
open Masking Vote


def toggleBit (k : N M) (a : Real M) :=
  tape (fun i => if i = k then bx (bit a i) 1 else bit a i)
theorem toggleD (p : Num A i) (d : RV A x) :
    RV A (fun t => toggleBit (i t) (x t)) := by
  apply FnV.tape (t:=fun t j => if j = i t then bx (bit (x t) j) 1 else bit (x t) j)
  unfold FnV; jl <;> exact d.up

theorem toggled (k : N M) (a : Real M) (i : N M) :
    bit (toggleBit k a) i = if i = k then bx (bit a i) 1 else bit a i := by
  have d : Inside (fun i => if i = k then bx (bit a i) 1 else bit a i) :=
    graph_exists (by jl)
  rw [toggleBit,d.bit_tape]
  split
  · rcases IU863.Readout.bit_cases a i with v|v <;> simp [v,bx,nz]
  exact bit_bool _ _

theorem toggle_inv (k : N M) (a : Real M) : toggleBit k (toggleBit k a) = a := by
  apply Real.by_bit; intro i
  rw [toggled,toggled]
  by_cases h : i = k <;> simp [h,bxlaw]
theorem toggle_flat (k : N M) (a b : Real M) (v : Agree a b m) :
    Agree (toggleBit k a) (toggleBit k b) m := by
  intro i l; rw [toggled,toggled,v i l]

theorem cancelPair {F : Real M → Z M} (d : ZR F) (e : Flat m F)
    (k : N M) (u : ∀ a, F (toggleBit k a) = -F a) : mass m F = 0 := by
  have t := massPerm (T:=toggleBit k) (fun _ _ _ p => toggleD (Num.const _) p)
    (toggle_inv _) (toggle_flat _) d e
  have g (a : Real M) : F (toggleBit k a) = (-1) * F a := by rw [u]; grind
  rw [massEq m g,massMul m d] at t
  grind

def member (m : N M) (s : Real M) (v : Fn M) (k : N M) :=
  ∃ i, i < m ∧ bit s i = 1 ∧ v i = k
def change (a b : Real M) (v : Fn M) (k : N M) :=
  ∀ i, bit b i = if v i = k then bx (bit a i) 1 else bit a i

variable {s t a b : Real M} {v : Fn M} {r : N M}

theorem memberD (s : Real M) (p : Inside v) (r : N M) (d : Num A i) :
    D A (fun t => member (i t) s v r) := by
  apply D.exN
  let q := Num.norm (V.last A)
  exact (q.lt d.up).and (((bitD (RV.const _) q).eq (Num.const _)).and
    (((FnV.fixed p).call q).eq (Num.const _)))

theorem member_s (m : N M) :
    member (S m) s v r ↔ member m s v r ∨ (bit s m = 1 ∧ v m = r) := by
  constructor
  · rintro ⟨i,u,w,e⟩
    rcases ltS.mp u with rfl|p
    · exact .inr ⟨w,e⟩
    exact .inl ⟨_,p,w,e⟩
  rintro (⟨i,u,w,e⟩|p)
  · exact ⟨i,IU823FO.trans u (next _),w,e⟩
  exact ⟨_,next _,p⟩

theorem change_sign (p : Inside v) (inj : ∀ i j, v i = v j → i = j) (d : change a b v r)
    (s : Real M) (m : N M) :
    chi m s b = if member m s v r then -chi m s a else chi m s a := by
  apply D.ind (r:=fun n => chi n s b = if member n s v r then -chi n s a else chi n s a)
    _ _ _ m
  · let w := Num.norm (V.root M)
    have c := chiD w (RV.const s) (RV.const a)
    exact (chiD w (RV.const s) (RV.const b)).eq (ZV.cond (memberD _ p _ w) c.neg c)
  · rw [chi0,chi0,ite_eq_right (fun ⟨_,h,_⟩ => (lt0 _ h).elim)]
  intro i z
  rw [chiS,chiS,z]
  by_cases h : bit s i = 1 ∧ v i = r
  · have e : ¬member i s v r := by
      rintro ⟨j,l,_,q⟩
      exact ne_of_lt l (inj _ _ (q.trans h.2.symm))
    rw [ite_eq_right e,ite_eq_left ((member_s _).mpr (.inr h))]
    rcases IU863.Readout.bit_cases a i with t|t <;>
      simp [negbit,d i,h.1,h.2,t,bx,nz,Ne.symm nz] <;> grind
  have y : negbit s b i ↔ negbit s a i := by
    unfold negbit; rw [d i]; split <;> grind
  have w : member (S i) s v r ↔ member i s v r := by rw [member_s]; simp [h]
  split <;> split <;> split <;> split <;> grind
end IU863.Labels.Walsh
end
