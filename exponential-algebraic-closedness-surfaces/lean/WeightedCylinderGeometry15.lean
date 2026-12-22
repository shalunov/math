module
public import WeightedCylinderJacobian15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {n e:ℕ}
theorem cylinder_prime {S:Set (Vec n)} (pr:ClosedPrime S):ClosedPrime (cylinder S):=by
  have sc (t:ℂ) (i:Fin (n+1)):Poly (fun z:Vec n=>timePair t z i):=Fin.cases (Poly.c t) (fun i=>Poly.x i) i
  obtain ⟨x₀,xs⟩:=pr.1
  refine ⟨⟨timePair 0 x₀,xs⟩,?_,?_⟩
  · intro y h;apply pr.2.1;intro f pf van
    exact h (f∘tailVec) (pf.comp _ (fun j=>Poly.x j.succ)) (fun y ys=>van _ ys)
  intro f g pf pg both
  have mixed (x:Vec n) (hx:x∈S) (t u:ℂ):f (timePair t x)*g (timePair u x)=0:=by
    let z:=fun v:Vec 1=>timePair (v 0) x
    have zp (i:Fin (n+1)):Poly (fun v:Vec 1=>z v i):=Fin.cases (Poly.x 0) (fun i=>Poly.c (x i)) i
    obtain ⟨F,ef⟩:=as_polynomial (pf.comp z zp)
    obtain ⟨G,eg⟩:=as_polynomial (pg.comp z zp)
    have zero:F*G=0:=by
      apply MvPolynomial.funext;intro v
      rw [map_mul,←ef,←eg,map_zero];exact both _ hx
    rcases mul_eq_zero.mp zero with h|h
    · have eq:=ef (fun _=>t);rw [h,map_zero] at eq;rw [show f (timePair t x)=0 from eq,zero_mul]
    · have eq:=eg (fun _=>u);rw [h,map_zero] at eq;rw [show g (timePair u x)=0 from eq,mul_zero]
  by_cases hf:∀y∈cylinder S,f y=0
  · exact Or.inl hf
  push_neg at hf;obtain ⟨y,ys,ne⟩:=hf
  refine Or.inr (fun w ws=>?_)
  rcases pr.2.2 (f∘timePair (y 0)) (g∘timePair (w 0)) (pf.comp _ (sc _)) (pg.comp _ (sc _)) (fun x xs=>mixed x xs _ _) with h|h
  · exact (ne (by simpa using h (tailVec y) ys)).elim
  · simpa using h (tailVec w) ws

theorem cylinder_dim_upper {S:Set (Vec n)} (up:¬AtLeast S id (e+1)):¬AtLeast (cylinder S) id ((e+1)+1):=by
  rintro ⟨s,dom⟩
  have choose:∃a:Fin ((e+1)+1),∀j,s (a.succAbove j)≠0:=by
    by_cases m:∃i,s i=0
    · obtain ⟨a,ha⟩:=m;exact ⟨a,fun j h=>Fin.succAbove_ne _ _ (s.injective (h.trans ha.symm))⟩
    · exact ⟨0,fun j h=>m ⟨_,h⟩⟩
  obtain ⟨a,away⟩:=choose
  let b:Fin (e+1)→Fin n:=fun j=>(s (a.succAbove j)).pred (away j)
  have be j:(b j).succ=s (a.succAbove j):=Fin.succ_pred _ _
  have bi:Function.Injective b:=fun i j h=>a.succAbove_right_injective (s.injective ((be i).symm.trans ((congrArg Fin.succ h).trans (be j))))
  apply up;refine ⟨⟨b,bi⟩,?_⟩;intro f pf van v
  let r:=fun x:Vec ((e+1)+1)=>fun j=>x (a.succAbove j)
  have z:=dom (f∘r) (pf.comp _ (fun j=>Poly.x (a.succAbove j))) (by
    intro x xs;change f (fun j=>x (s (a.succAbove j)))=0
    rw [show (fun j=>x (s (a.succAbove j)))=(fun j=>tailVec x (b j)) from funext fun j=>congrArg x (be j).symm];exact van _ xs)
    (a.insertNth 0 v)
  simpa only [Function.comp_apply,r,Fin.insertNth_apply_succAbove] using z

theorem cylinder_dominant {S:Set (Vec n)} {π:Vec n→Vec e} (h:Dominant S π):Dominant (cylinder S) (cylProjection π):=by
  intro f pf van z
  let t:=z 0
  have p:Poly (f∘timePair t):=pf.comp _ (fun i=>Fin.cases (Poly.c t) (fun j=>Poly.x j) i)
  have eq:=h _ p (fun x xs=>van (timePair t x) xs) (tailVec z)
  simpa only [Function.comp_apply,t,timePair_tail] using eq
end EAC.ResultI.Weighted15
end
