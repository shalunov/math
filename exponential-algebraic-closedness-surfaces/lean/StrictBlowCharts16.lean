module
public import StrictBlowMeasure16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Toric16.Blow
open Newton
variable {d:ℕ}

def cube (d:ℕ):Set (Vec d):={z|∀j,‖z j‖≤1}
def blowMap (i j:Fin d) (z:Vec d):Vec d:=fun k=>z k*(if k=j then z i else 1)
def liftNat (i j:Fin d) (a:Fin d→ℕ):Fin d→ℕ:=fun k=>a k+(if k=i then a j else 0)
def intRow (a:Fin d→ℕ):Fin d→ℤ:=fun j=>(a j:ℤ)

theorem blow_an (i j:Fin d) (z:Vec d):AnalyticAt ℂ (blowMap i j) z:=by
  have c (l:Fin d):AnalyticAt ℂ (fun x:Vec d=>x l) z:=analyticAt_pi_iff.mp analyticAt_id l
  apply analyticAt_pi_iff.mpr;intro k
  by_cases h:k=j
  · simpa only [blowMap,if_pos h] using (c k).fun_mul (c i)
  simpa only [blowMap,if_neg h,mul_one] using c k
theorem blow_cube (i j:Fin d) {z:Vec d} (sz:z∈cube d):blowMap i j z∈cube d:=by
  intro k;change ‖z k*(if k=j then z i else 1)‖≤1
  split
  · rw [norm_mul];exact mul_le_one₀ (sz k) (norm_nonneg _) (sz i)
  simpa using sz k

theorem mono_pull (i j:Fin d) (a:Fin d→ℕ) (z:Vec d):monom a (blowMap i j z)=monom (liftNat i j a) z:=by
  unfold monom
  simp only [blowMap,liftNat,mul_pow,pow_add,Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single j,Finset.prod_eq_single i]
  · simp
  · intro k _ ne;simp [ne]
  · simp
  · intro k _ ne;simp [ne]
  · simp

theorem lift_signed (i j:Fin d) (a b:Fin d→ℕ):intRow (liftNat i j a)-intRow (liftNat i j b)=
    replace (intRow a-intRow b) i j:=by
  funext k;by_cases h:k=i
  · subst k;simp [intRow,replace,liftNat];ring
  simp [intRow,replace,liftNat,h,Function.update_of_ne h]

theorem blow_preimage (i j:Fin d) (ne:i≠j) {x:Vec d} (sx:x∈cube d) (lt:‖x j‖≤‖x i‖):
    ∃z∈cube d,blowMap i j z=x:=by
  let z:=Function.update x j (x j/x i)
  have zero (h:x i=0):x j=0:=norm_le_zero_iff.mp (by simpa [h] using lt)
  have val: z j=x j/x i:=Function.update_self ..
  have other (k) (h:k≠j):z k=x k:=Function.update_of_ne h ..
  refine ⟨z,?_,?_⟩
  · intro k;by_cases eq:k=j
    · subst k;rw [val];by_cases h:x i=0
      · simp [h]
      rw [norm_div,div_le_one (norm_pos_iff.mpr h)];exact lt
    rw [other _ eq];exact sx k
  funext k;by_cases eq:k=j
  · subst k;simp only [blowMap,if_true,val,other i ne];by_cases h:x i=0
    · simp [h,zero h]
    exact div_mul_cancel₀ _ h
  simp [blowMap,eq,other _ eq]

inductive Recipe (d:ℕ) where
  | id
  | branch (i j:Fin d) (ne:i≠j) (next:Recipe d)
deriving DecidableEq
def Recipe.map:Recipe d→Vec d→Vec d
  | .id=>_root_.id
  | .branch i j _ tail=>blowMap i j ∘ tail.map
def Recipe.order:Recipe d→(Fin d→ℕ)→(Fin d→ℕ)
  | .id=>_root_.id
  | .branch i j _ tail=>tail.order ∘ liftNat i j

theorem Recipe.pull (T:Recipe d) (a:Fin d→ℕ) (z:Vec d):monom a (T.map z)=monom (T.order a) z:=by
  induction T generalizing a with
  | id=>rfl
  | branch i j _ t ih=>exact (mono_pull i j a (t.map z)).trans (ih _)

theorem Recipe.analytic (T:Recipe d) (z:Vec d):AnalyticAt ℂ T.map z:=by
  induction T with | id=>exact analyticAt_id | branch i j ne t ih=>exact (blow_an i j _).comp ih
theorem Recipe.inside (T:Recipe d) {z:Vec d} (sz:z∈cube d):T.map z∈cube d:=by
  induction T with | id=>exact sz | branch i j ne t ih=>exact blow_cube i j ih
theorem Recipe.monotone (T:Recipe d):Monotone T.order:=by
  induction T with
  | id=>exact fun _ _ h=>h
  | branch i j _ t ih=>
    intro a b h;apply ih;intro k;unfold liftNat;by_cases e:k=i
    · subst k;simpa using Nat.add_le_add (h i) (h j)
    simpa [e] using h k

end EAC.ResultI.Toric16.Blow
end
