import IU863Transitions
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 4800

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels
universe u
variable {M : Model.{u}}
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {x y z : Γ → Real M} {f g : Γ → M.obj}

namespace Masking
variable {a b r s : Real M} {n i j : N M}

theorem coords (n : N M) : cp (lo n) (hi n) = n := by
  have v : ∃ i j : N M, n = cp i j := by
    apply D.ind (r:=fun n => ∃ i j : N M, n = cp i j) _ _ _ n
    · fd
    · exact ⟨0,0,by rw [cp,p0,p0,tri,iter_zero _ stT]⟩
    rintro _ ⟨i,j,rfl⟩
    rcases casesN i with rfl|⟨i,rfl⟩
    · refine ⟨S j,0,?_⟩
      rw [cp,cp,p0,p0,ts,ps]; simp
    · exact ⟨i,S j,by rw [cp,cp,sp,ps,ps]⟩
  obtain ⟨i,j,rfl⟩ := v
  rw [lo_cp,hi_cp]

def left (a : Real M) := tape (fun i => bit a (ev i))
def right (a : Real M) := tape (fun i => bit a (S (ev i)))
def swap (a : Real M) := join (right a) (left a)
def row (i : N M) := lo (div2 (lo i))
def mix (a : Real M) := tape (fun i => bx (bit (left a) i) (bit (right a) (row i)))
def mask (a : Real M) := join (mix a) (right a)

theorem leftD (v : RV A x) : RV A (fun t => left (x t)) :=
  let p := Num.norm (V.last A)
  FnV.tape (bitD v.up (p.add p))
theorem rightD (v : RV A x) : RV A (fun t => right (x t)) :=
  let p := Num.norm (V.last A)
  FnV.tape (bitD v.up (p.add p).s)
theorem rowD {i : Γ → N M} (p : Num A i) : Num A (fun z => row (i z)) :=
  ((FnV.fixed (compDiv (M:=M) id).1).call p.lo).lo
theorem mixD (v : RV A x) : RV A (fun t => mix (x t)) :=
  let p := Num.norm (V.last A)
  FnV.tape ((bitD (leftD v).up p).bx (bitD (rightD v).up (rowD p)))
theorem maskD (v : RV A x) : RV A (fun t => mask (x t)) :=
  (mixD v).join (rightD v)
theorem swapD (v : RV A x) : RV A (fun t => swap (x t)) :=
  (rightD v).join (leftD v)

theorem left_bit (a : Real M) (i : N M) : bit (left a) i = bit a (ev i) := by
  have h : Inside (fun j => bit a (ev j)) :=
    ((Computes.self (bitIn a)).ap (Computes.ident.add Computes.ident)).1
  exact (h.bit_tape i).trans (bit_bool _ _)
theorem right_bit (a : Real M) (i : N M) : bit (right a) i = bit a (S (ev i)) := by
  have h : Inside (fun j => bit a (S (ev j))) :=
    ((Computes.self (bitIn a)).ap (Computes.ident.add Computes.ident).succ).1
  exact (h.bit_tape i).trans (bit_bool _ _)
theorem left_join (r s : Real M) : left (join r s) = r :=
  Real.by_bit (fun i => (left_bit _ i).trans (join_spec r s i).1)
theorem right_join (r s : Real M) : right (join r s) = s :=
  Real.by_bit (fun i => (right_bit _ i).trans (join_spec r s i).2)
theorem split_join (a : Real M) : join (left a) (right a) = a := by
  apply Real.by_bit
  intro i
  rcases parity i with ⟨j,rfl|rfl⟩
  · exact (join_spec _ _ j).1.trans (left_bit _ _)
  exact (join_spec _ _ j).2.trans (right_bit _ _)

theorem left_le (a : Real M) : TLe (left a) a := by
  have h := join_l (left a) (right a)
  rwa [split_join] at h
theorem right_le (a : Real M) : TLe (right a) a := by
  have h := join_r (left a) (right a)
  rwa [split_join] at h
theorem mix_comp (a : Real M) :
    Computes (bit a) (fun i => bx (bit (left a) i) (bit (right a) (row i))) :=
  Computes.bx (left_le a) (Computes.ap (right_le a)
    ((compDiv _).ap Computes.ident.left).left)
theorem mix_bit (a : Real M) (i : N M) :
    bit (mix a) i = bx (bit (left a) i) (bit (right a) (row i)) := by
  rw [mix,(mix_comp a).1.bit_tape]
  rcases Readout.bit_cases (left a) i with h|h <;>
    rcases Readout.bit_cases (right a) (row i) with k|k <;> simp [h,k,bx,nz]

theorem mask_twice (a : Real M) : mask (mask a) = a := by
  have e : mix (mask a) = left a := by
    apply Real.by_bit; intro i
    rw [mix_bit,mask,left_join,right_join,mix_bit,bxlaw,bit_bool]
  rw [mask,e,mask,right_join,split_join]
theorem swap_twice (a : Real M) : swap (swap a) = a := by
  rw [swap,swap,right_join,left_join,split_join]
theorem mask_le (a : Real M) : TLe (mask a) a :=
  join_le ((mix_comp a).cong (fun i => (mix_bit a i).symm)) (right_le a)
theorem swap_le (a : Real M) : TLe (swap a) a :=
  join_le (right_le a) (left_le a)
theorem mask_degree (a : Real M) : degree a = degree (mask a) :=
  (degree_eq _ _).mpr ⟨by simpa only [mask_twice] using mask_le (mask a),mask_le a⟩
theorem swap_degree (a : Real M) : degree a = degree (swap a) :=
  (degree_eq _ _).mpr ⟨by simpa only [swap_twice] using swap_le (swap a),swap_le a⟩

theorem row_le (i : N M) : row i ≤ i := by
  have e := cpL (lo i) (hi i)
  rw [coords] at e
  apply ll _ e
  unfold row
  rcases parity (lo i) with ⟨j,h|h⟩
  · rw [h,div_even,lo_cp]; exact leP _ _
  rw [h,div_odd,lo_cp]; exact ll (leP _ _) (.inr (next _))

theorem split_agree (u : Agree a b (ev n)) :
    Agree (left a) (left b) n ∧ Agree (right a) (right b) n := by
  constructor <;> intro i h
  · rw [left_bit,left_bit]; exact u _ (trans (next _) (evlt h))
  rw [right_bit,right_bit]; exact u _ (evlt h)
theorem join_agree {c d : Real M} (p : Agree a b n) (q : Agree c d n) :
    Agree (join a c) (join b d) (ev n) := by
  intro i h
  rcases parity i with ⟨j,rfl|rfl⟩
  · have l : j < n := (split_lt _ _).resolve_right (fun v =>
      nlt (ll (monoL _ v) (monoR _ v)) h)
    exact (join_spec _ _ j).1.trans ((p j l).trans (join_spec _ _ j).1.symm)
  have l : j < n := (split_lt _ _).resolve_right (fun v =>
    nlt (ll (monoL _ v) (monoR _ v)) (trans (next _) h))
  exact (join_spec _ _ j).2.trans ((q j l).trans (join_spec _ _ j).2.symm)
theorem mask_agree (p : Agree a b (ev n)) : Agree (mask a) (mask b) (ev n) := by
  obtain ⟨l,r⟩ := split_agree p
  refine join_agree (fun i h => ?_) r
  rw [mix_bit,mix_bit,l i h,r _ (llt (row_le _) h)]
theorem swap_agree (p : Agree a b (ev n)) : Agree (swap a) (swap b) (ev n) :=
  join_agree (split_agree p).2 (split_agree p).1
end Masking

end IU863.Labels
end
