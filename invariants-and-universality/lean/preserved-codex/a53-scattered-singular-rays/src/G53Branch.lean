import G53Group
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Fintype.Prod

/-!
Normal closure and independent rigid insertions for the first Grigorchuk group.
We give a finite list of coset representatives, allowing repetitions.
-/
noncomputable section
namespace G53

def K : Subgroup Γ := Subgroup.normalClosure ({(a*b)*(a*b)} : Set Γ)

instance K_normal : K.Normal := Subgroup.normalClosure_normal

theorem square_mem_K : (a*b)*(a*b) ∈ K :=
  Subgroup.subset_normalClosure (Set.mem_singleton _)


namespace Rigid

def Fixes (g : Γ) : Prop := ∀ i : Bool, run g [i] = [i]

theorem fixes_mul {g h : Γ} (u : Fixes g) (v : Fixes h) : Fixes (g*h) :=
  fun i => by rw [run_mul,v i,u i]

theorem fixes_inv {g : Γ} (v : Fixes g) : Fixes g⁻¹ :=
  fun i => by
    calc
      run g⁻¹ [i] = run g⁻¹ (run g [i]) := congrArg _ (v i).symm
      _ = [i] := by rw [← run_mul,inv_mul_cancel,run_one]

theorem inv_sec {g : Γ} (v : Fixes g) (i : Bool) :
    sec g⁻¹ [i] = (sec g [i])⁻¹ := by
  apply (inv_eq_of_mul_eq_one_right _).symm
  have t := sec_mul g g⁻¹ [i]
  rw [mul_inv_cancel,sec_one,fixes_inv v i] at t
  exact t.symm

theorem powered (g : Γ) (v : Fixes g) (n : ℕ) (h : ∀ i : Bool, sec g [i]^n = 1) :
    g^n = 1 := by
  have step (i : Bool) (m : ℕ) : run (g^m) [i] = [i] ∧ sec (g^m) [i] = (sec g [i])^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ,run_mul,sec_mul,v i,ih.1,ih.2,pow_succ]
      exact ⟨rfl,rfl⟩
  apply run_faithful
  intro w
  cases w with
  | nil => rw [run_nil,run_nil]
  | cons i w =>
    rw [← List.singleton_append,run_append,(step i n).1,(step i n).2,h i,run_one,run_one]

theorem ad_four : (a*d)^4 = 1 := by
  rw [show 4 = 2*2 from rfl,pow_mul,pow_two (a*d)]
  apply powered
  · intro i
    simp [run_mul]
  · intro i
    cases i <;> simp [sec_mul,run_mul,pow_two]

end Rigid

theorem ac_eight : (a*c)^8 = 1 := by
  have da : (d*a)^4 = 1 := by
    simpa only [← inv_pow,mul_inv_rev,inv_a,inv_d,inv_one] using congrArg Inv.inv Rigid.ad_four
  rw [show 8 = 2*4 from rfl,pow_mul,pow_two]
  apply Rigid.powered
  · intro i
    simp [run_mul]
  · intro i
    cases i <;> simp [sec_mul,run_mul,da,Rigid.ad_four]

/-!
The finite quotient calculation uses the normal forms b^i a^j (ac)^n.
Only the final exponent needs reducing modulo eight.
-/
namespace QuotForms
variable {H : Type} [Group H]

def entry (A B C : H) (i j : Bool) (n : ℕ) :=
  (if i then B else 1) * ((if j then A else 1) * (A*C)^n)

def Form (A B C x : H) := ∃ i j n, x = entry A B C i j n

theorem closed {A B C : H} (hA : A*A = 1) (hB : B*B = 1) (hC : C*C = 1)
    (hBA : B*A = A*B) (hBC : B*C = C*B) (hAC : (A*C)^8 = 1)
    {x : H} (hx : Form A B C x) :
    Form A B C (A*x) ∧ Form A B C (B*x) ∧ Form A B C (C*x) := by
  obtain ⟨i,j,n,rfl⟩ := hx
  have ab : A * (if i then B else 1) = (if i then B else 1) * A := by
    cases i <;> simp [hBA]
  have cb : C * (if i then B else 1) = (if i then B else 1) * C := by
    cases i <;> simp [hBC]
  refine ⟨⟨i,!j,n,?_⟩,⟨!i,j,n,?_⟩,?_⟩
  · unfold entry
    rw [← mul_assoc,ab,mul_assoc,← mul_assoc A]
    cases j <;> simp [hA]
  · unfold entry
    rw [← mul_assoc]
    cases i <;> simp [hB]
  · have ca : C*A = (A*C)^7 := by
      apply mul_left_cancel (a:=A*C)
      rw [← pow_succ',hAC,mul_assoc,← mul_assoc C,hC,one_mul,hA]
    cases j
    · refine ⟨i,true,1+n,?_⟩
      unfold entry
      rw [← mul_assoc,cb,mul_assoc,pow_add,pow_one]
      simp only [Bool.false_eq_true,ite_false,ite_true,one_mul]
      rw [← mul_assoc A,← mul_assoc A,hA,one_mul]
    · refine ⟨i,false,7+n,?_⟩
      unfold entry
      rw [← mul_assoc,cb,mul_assoc,pow_add]
      simp only [Bool.false_eq_true,ite_false,ite_true,one_mul]
      rw [← mul_assoc C,ca]

theorem reduce {t : H} (ht : t^8 = 1) (n : ℕ) : t^n = t^(n%8) := by
  calc
    t^n = t^(n%8 + 8*(n/8)) := congrArg (t^·) (Nat.mod_add_div n 8).symm
    _ = t^(n%8) := by rw [pow_add,pow_mul,ht,one_pow,mul_one]

theorem cover {G : Type} [Group G] (a b c : G) (q : G →* H)
    (h : ∀ g, Form (q a) (q b) (q c) (q g)) (period : (q a * q c)^8 = 1) :
    ∃ S : Set G, S.Finite ∧ ∀ g : G, ∃ r ∈ S, q r = q g := by
  let f (p : Bool × Bool × Fin 8) := entry a b c p.1 p.2.1 p.2.2.val
  refine ⟨Set.range f,Set.finite_range _,fun g => ?_⟩
  obtain ⟨i,j,n,e⟩ := h g
  let t : Fin 8 := ⟨n%8,Nat.mod_lt _ (by decide)⟩
  refine ⟨f (i,j,t),⟨_,rfl⟩,?_⟩
  rw [e]
  change q (entry a b c i j (n % 8)) = _
  unfold entry
  rw [map_mul,map_mul,map_pow,map_mul,reduce period n]
  simp only [apply_ite q,map_one]

end QuotForms
theorem cosets : ∃ S : Set Γ, S.Finite ∧ ∀ g : Γ, ∃ r ∈ S, r⁻¹ * g ∈ K := by
  let q := QuotientGroup.mk' K
  have A : q a * q a = 1 := by rw [← map_mul,aa,map_one]
  have B : q b * q b = 1 := by rw [← map_mul,bb,map_one]
  have C : q c * q c = 1 := by rw [← map_mul,cc,map_one]
  have BA : q b * q a = q a * q b := by
    have sq : (q a * q b) * (q a * q b) = 1 := by
      rw [← map_mul,← map_mul]
      exact (QuotientGroup.eq_one_iff _).mpr square_mem_K
    have t := inv_eq_of_mul_eq_one_right sq
    rwa [mul_inv_rev,inv_eq_of_mul_eq_one_right B,inv_eq_of_mul_eq_one_right A] at t
  have BC : q b * q c = q c * q b := by rw [← map_mul,← map_mul,bc,cb]
  have AC : (q a * q c)^8 = 1 := by rw [← map_mul,← map_pow,ac_eight,map_one]
  have h : ∀ g, QuotForms.Form (q a) (q b) (q c) (q g) := by
    refine generated (P:=fun g => QuotForms.Form (q a) (q b) (q c) (q g))
      ⟨false,false,0,by simp [QuotForms.entry]⟩ ?_
    intro s hs g ih
    have l := QuotForms.closed A B C BA BC AC ih
    rw [map_mul]
    rcases hs with rfl|rfl|rfl|rfl
    · exact l.1
    · exact l.2.1
    · exact l.2.2
    · rw [← bc,map_mul,mul_assoc]
      exact (QuotForms.closed A B C BA BC AC l.2.2).2.1
  obtain ⟨S,hfin,f⟩ := QuotForms.cover a b c q h AC
  refine ⟨S,hfin,fun g => ?_⟩
  obtain ⟨r,hr,l⟩ := f g
  refine ⟨r,hr,(QuotientGroup.eq_one_iff _).mp ?_⟩
  change q (r⁻¹ * g) = 1
  rw [map_mul,map_inv,l,inv_mul_cancel]

namespace Rigid

/-- The projection of the level-one stabilizer onto its true section is onto. -/
theorem project : ∀ g : Γ, ∃ v : Γ, Fixes v ∧ sec v [true] = g := by
  refine generated (P:=fun g => ∃ v : Γ, Fixes v ∧ sec v [true] = g)
    ⟨1,fun i => run_one [i],sec_one _⟩ ?_
  rintro s hs g ⟨v,u,t⟩
  have ex : ∃ k : Γ, Fixes k ∧ sec k [true] = s := by
    rcases hs with rfl|rfl|rfl|rfl
    · exact ⟨a*b*a,fun i => by simp [run_mul],by simp [sec_mul]⟩
    · exact ⟨d,run_d,sec_d true⟩
    · exact ⟨b,run_b,sec_b true⟩
    · exact ⟨c,run_c,sec_c true⟩
  obtain ⟨k,w,z⟩ := ex
  exact ⟨k*v,fixes_mul w u,by rw [sec_mul,u true,z,t]⟩

/-- The subgroup of insertions into the true subtree realized by elements of K. -/
def insertions : Subgroup Γ where
  carrier := {g | ∃ k ∈ K, Fixes k ∧ sec k [false] = 1 ∧ sec k [true] = g}
  one_mem' := ⟨1,K.one_mem,fun i => run_one [i],sec_one _,sec_one _⟩
  mul_mem' := by
    rintro g h ⟨k,hk,u,z,t⟩ ⟨l,hl,v,y,s⟩
    exact ⟨k*l,K.mul_mem hk hl,fixes_mul u v,by rw [sec_mul,v false,z,y,one_mul],
      by rw [sec_mul,v true,t,s]⟩
  inv_mem' := by
    rintro g ⟨k,hk,u,z,t⟩
    exact ⟨k⁻¹,K.inv_mem hk,fixes_inv u,by rw [inv_sec u,z,inv_one],by rw [inv_sec u,t]⟩

instance insertions_normal : insertions.Normal where
  conj_mem := by
    rintro g ⟨k,hk,u,z,t⟩ h
    obtain ⟨l,v,y⟩ := project h
    refine ⟨l*k*l⁻¹,K_normal.conj_mem k hk l,fixes_mul (fixes_mul v u) (fixes_inv v),?_,?_⟩
    · rw [sec_mul,fixes_inv v false,sec_mul,u false,z,mul_one,inv_sec v,mul_inv_cancel]
    · rw [sec_mul,fixes_inv v true,sec_mul,u true,t,inv_sec v,y]

/-- Writing k=(ab)^2, the commutator k⁻¹dkd realizes (1,ckc). -/
theorem insert_square : (a*b)*(a*b) ∈ insertions := by
  let k := (a*b)*(a*b)
  have hk : k ∈ K := square_mem_K
  have u : Fixes k := fun i => by simp [k,run_mul]
  have h : c*k*c ∈ insertions := by
    have f : Fixes d := run_d
    have sub : d*k*d ∈ K := by simpa only [inv_d] using K_normal.conj_mem k hk d
    refine ⟨k⁻¹*(d*k*d),K.mul_mem (K.inv_mem hk) sub,
      fixes_mul (fixes_inv u) (fixes_mul (fixes_mul f u) f),?_,?_⟩
    · rw [sec_mul,fixes_mul (fixes_mul f u) f false,inv_sec u,
        sec_mul (d*k) d,f false,sec_mul d k,u false]
      simp
    · rw [sec_mul,fixes_mul (fixes_mul f u) f true,inv_sec u,
        sec_mul (d*k) d,f true,sec_mul d k,u true]
      have r : sec k [true] = a*c := by simp [k,sec_mul,run_mul]
      rw [r,mul_inv_rev,inv_a,inv_c,sec_d]
      change (c*a)*(b*(a*c)*b) = c*((a*b)*(a*b))*c
      simp only [mul_assoc,cb,bc]
  have back := insertions_normal.conj_mem _ h c
  rwa [inv_c,← mul_assoc,← mul_assoc,cc,one_mul,mul_assoc,cc,mul_one] at back

theorem right : K ≤ insertions :=
  Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr insert_square)

end Rigid

/-- A rigid copy on either first-level branch, with the lift itself lying in K. -/
theorem branch (i : Bool) (g : Γ) (hg : g ∈ K) :
    ∃ k ∈ K, (∀ j : Bool, run k [j] = [j]) ∧
      (∀ j : Bool, sec k [j] = if j = i then g else 1) := by
  obtain ⟨k,hk,u,z,t⟩ := Rigid.right hg
  cases i
  · have sub : a*k*a ∈ K := by simpa only [inv_a] using K_normal.conj_mem k hk a
    refine ⟨a*k*a,sub,fun i => ?_,fun i => ?_⟩
    · rw [run_mul,run_a,run_mul,u,run_a,Bool.not_not]
    · rw [sec_mul,run_a,sec_mul,u,sec_a,sec_a,one_mul,mul_one]
      cases i <;> simp [z,t]
  · exact ⟨k,hk,u,fun j => by cases j <;> simp [z,t]⟩

end G53
