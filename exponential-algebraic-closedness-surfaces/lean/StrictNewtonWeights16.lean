module
public import StrictCompactGraph16
@[expose] public section
noncomputable section
open Set Filter Topology Finset
open scoped Classical
namespace EAC.ResultI.Toric16.Newton
variable {d:ℕ}

def weight (w e:Fin d→ℕ) : ℕ:=∑i,w i*e i

/-- A positive integral weight separates all distinct exponent vectors in
a fixed finite support; this choice will work across all discriminants. -/
theorem separate (S:Finset (Fin d→ℕ)):
    ∃ w:Fin d→ℕ,(∀i,0<w i) ∧ Set.InjOn (weight w) S := by
  induction d with
  | zero=>exact ⟨Fin.elim0,(fun i=>nomatch i),fun _ _ _ _ _=>Subsingleton.elim ..⟩
  | succ d ih=>
    let T:=S.image (fun a=>Fin.tail a)
    obtain ⟨w,pw,sep⟩:=ih T
    let B:=S.sup (fun a=>a 0)+1
    let u:Fin (d+1)→ℕ:=Fin.cons 1 (fun i=>B*w i)
    have cmp (a:Fin (d+1)→ℕ):weight u a=a 0+B*weight w (Fin.tail a):=by
      simp only [weight,Fin.sum_univ_succ,Fin.cons_zero,u,one_mul,Fin.cons_succ,
        Fin.tail,Finset.mul_sum];congr 1;apply Finset.sum_congr rfl;intro j _;ring
    refine ⟨u,?_,?_⟩
    · intro i;refine Fin.cases ?_ (fun j=>?_) i
      · simp [u]
      change 0<B*w j;exact Nat.mul_pos (Nat.zero_lt_succ _) (pw j)
    intro a ha b hb eq
    rw [cmp,cmp] at eq
    have la:a 0<B:=Nat.lt_succ_of_le (Finset.le_sup (f:=fun v=>v 0) ha)
    have lb:b 0<B:=Nat.lt_succ_of_le (Finset.le_sup (f:=fun v=>v 0) hb)
    have ez:a 0=b 0:=by
      have z:=congrArg (·%B) eq
      simpa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt la,Nat.mod_eq_of_lt lb] using z
    rw [ez] at eq
    have tail:=sep (Finset.mem_image_of_mem (fun a=>Fin.tail a) ha)
      (Finset.mem_image_of_mem (fun a=>Fin.tail a) hb)
      (Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ _) (Nat.add_left_cancel eq))
    funext i;exact Fin.cases ez (fun j=>congrFun tail j) i

def monom (a:Fin d→ℕ) (z:Vec d):ℂ:=∏i,z i^a i
def clock (z:Vec d):ℂ:=∏i,z i
def change (w:Fin d→ℕ) (B:ℕ) (z:Vec d) :Vec d:=fun i=>z i*clock z^(B*w i)
def exponent (w:Fin d→ℕ) (B:ℕ) (a:Fin d→ℕ):Fin d→ℕ:=fun j=>a j+B*weight w a

theorem monom_change (w:Fin d→ℕ) (B:ℕ) (a:Fin d→ℕ) (z:Vec d):
    monom a (change w B z)=monom (exponent w B a) z := by
  simp only [monom,change,exponent,mul_pow,←pow_mul,Finset.prod_mul_distrib,pow_add]
  congr 1
  rw [Finset.prod_pow_eq_pow_sum,Finset.prod_pow]
  congr 1
  rw [weight,Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;ring

theorem finite_power_solve (w:Fin d→ℕ) (B:ℕ) {x:Vec d} (hx:Torus x):
    ∃z:Vec d,Torus z ∧ change w B z=x := by
  let L:=∑i,B*w i
  obtain ⟨t,eq⟩:=IsAlgClosed.exists_pow_nat_eq (clock x) (n:=L+1) (by omega)
  have nzx:clock x≠0:=Finset.prod_ne_zero_iff.mpr (fun i _=>hx i)
  have nz:t≠0:=by rintro rfl;simp_all
  let z:Vec d:=fun i=>x i/t^(B*w i)
  have cz:clock z=t:=by
    change ∏i,(x i/t^(B*w i))=t
    rw [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum]
    change clock x/t^L=t
    rw [←eq,pow_succ];field_simp
  exact ⟨z,fun i=>div_ne_zero (hx i) (pow_ne_zero _ nz),funext fun i=>by
    simp [change,cz,z,pow_ne_zero _ nz]⟩

end EAC.ResultI.Toric16.Newton
end
