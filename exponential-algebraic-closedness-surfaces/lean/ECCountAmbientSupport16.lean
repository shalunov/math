module
public import ECCountCharacterSupport16
@[expose] public section
noncomputable section
open Set Matrix Finset
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
variable {n:ℕ}{Y:Set (Point n)}{T B:Set (Fin n)}
private def vary (B:Set (Fin n)) (y:Vec n):Vec n:=fun j=>if j∈B then y j else 0
private theorem lin_vary {a:Row n}(h:Supported B a)(y:Vec n):lin a (vary B y)=lin a y:=by
  unfold lin;apply Finset.sum_congr rfl;intro j _;by_cases s:j∈B
  · simp [vary,s]
  · simp [vary,s,h j s]
private theorem scaled_read (A:BlockEquation Y B T)(h:Disjoint B T)(x:Point n)(y:Vec n):
    let z:Point n:=(x.1,x.2*expo (vary B y))
    blockRead A z=∑i,(A.c i (coords x)*chi (A.row i) x.2)*Complex.exp (lin (A.row i) y):=by
  intro z;unfold blockRead;apply Finset.sum_congr rfl;intro i _
  have ce:=A.dependsOn i z x rfl (by
    intro j jm
    exact (show x.2 j*Complex.exp (if j∈B then y j else 0)=x.2 j by simp [show j∉B from fun jb=>Set.disjoint_left.mp h jb jm]))
  rw [ce];change _*chi _ (x.2*expo (vary B y))=_
  have prod (r:Row n) (x z:Vec n):chi r (x*z)=chi r x*chi r z:=by simp [chi,mul_zpow,Finset.prod_mul_distrib]
  rw [prod,chi_expo,lin_vary (A.supp i),mul_assoc]
theorem support_of_read_eq (A D:BlockEquation Y B T)(dis:Disjoint B T)(ty:∀x∈Y,Torus x.2)
    (eq:∀x:Point n,Torus x.2→blockRead A x=blockRead D x):Set.range A.row=Set.range D.row:=by
  have inc (A D:BlockEquation Y B T) (same:∀x:Point n,Torus x.2→blockRead A x=blockRead D x):
      Set.range A.row⊆Set.range D.row:=by
    rintro _ ⟨i,rfl⟩;obtain ⟨p,hp,c⟩:=A.nonzero i
    apply rows_detect A.row D.row A.distinct (fun i=>A.c i (coords p)*chi (A.row i) p.2)
      (fun i=>D.c i (coords p)*chi (D.row i) p.2) _ i (mul_ne_zero c (mon_torus A.row (ty p hp) i))
    intro y
    rw [←scaled_read A dis p y,←scaled_read D dis p y]
    apply same;exact fun j=>mul_ne_zero (ty p hp j) (expo_torus _ j)
  exact Set.Subset.antisymm (inc A D eq) (inc D A fun x tx=>(eq x tx).symm)
end EAC.ResultI.Weighted15.Block16
end
