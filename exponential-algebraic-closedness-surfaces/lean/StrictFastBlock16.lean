module
public import StrictBlockDisplay16
@[expose] public section
noncomputable section
open Set Matrix AddMonoidAlgebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K : Type} [Field K] [Algebra ℂ K] {n k m r : ℕ}
    {V : Set (Point n)} {q : (Point n → ℂ) →ₐ[ℂ] K}
theorem strict_fast_span (hq : Generic V q) (hV : Surface V) (A : Rows k n) (st : Strict V)
    (B : Rows n k) (C : Rows m n) (D : Rows n m) (dims : k+m=n) (split : B*A+D*C=1)
    (lo : AtLeast V (EAC.joint A) (k+1)) (hi : ¬AtLeast V (EAC.joint A) (k+2))
    (F : LaurentRing (slowField q A) m) (hF : Irreducible F) (hz : relativeEval hq hV.1.1 A C F = 0) :
    FullQ (supportDirections F) := by
  classical
  by_contra hn
  obtain ⟨r,pos,lt,U,a,ind,supp⟩ := smaller_row_space F hF hn
  obtain ⟨e1,e2,e3,e4⟩ := complement_blocks A B C D dims split
  let W := combined A (U*C)
  have hh := st.2 (k+r) (by omega) (by omega) W (combined_indep A B C D e1 e2 e3 e4 U ind)
  obtain ⟨s,hs⟩ := hh
  have alg : AlgebraicIndependent ℂ (fun i => q (fun p => block W p (s i))) :=
    indep_of_dominant hs fun _ hf => q_project hV.1.1 hq W
      (hf.comp (fun z i => z (s i)) (fun _ => Poly.x _))
  choose x he using projected_lifts hq hV.1.1 A C U
  let ψ := (relativeEval hq hV.1.1 A C).comp (coset U.vecMulLinear.toAddMonoidHom 1)
  have ind' : AlgebraicIndependent ℂ (ψ.restrictScalars ℂ ∘ (x ∘ s)) := by
    apply AlgebraicIndependent.of_comp (totalField q).val
    change AlgebraicIndependent ℂ (fun i => (ψ (x (s i)) : K))
    have eq : (fun i => (ψ (x (s i)) : K)) = (fun i => q (fun p => block W p (s i))) := funext fun i => he (s i)
    rwa [eq]
  have := projected_rank_drop _ F hF.ne_zero hz a _ supp (slowField_degree hq hV.1.1 A lo hi) _ ind'
  omega

theorem fast_record (hq:Generic V q)(surf:Surface V)(st:Strict V)
    (s:Fin k↪Fin n)(e:Fin m↪Fin n)(ds:k+m=n)
    (B:Rows n k)(D:Rows n m)(split:B*(selectRows s)+D*(selectRows e)=1)
    (lo:AtLeast V (EAC.joint (selectRows s)) (k+1))(hi:¬AtLeast V (EAC.joint (selectRows s)) (k+2)):
    ∃F:LaurentRing (slowField q (selectRows s)) m,Prime F ∧
      (∀G,relativeEval hq surf.1.1 (selectRows s) (selectRows e) G=0 ↔ F∣G) ∧
      FullQ (supportDirections F) ∧ Nonempty (FaithfulDisplay V q s e F):=by
  obtain ⟨F,pf,ker⟩:=generic_relative_equation hq surf.1.1 surf.2.1 (selectRows s) B (selectRows e) D split ds lo hi
  have z:relativeEval hq surf.1.1 (selectRows s) (selectRows e) F=0:=(ker F).mpr (dvd_refl F)
  exact ⟨F,pf,ker,strict_fast_span hq surf (selectRows s) st B (selectRows e) D ds split lo hi F pf.irreducible z,display_genuine_block surf.1.1 hq s e F z⟩
end EAC.ResultI.Weighted15.Block16
end
