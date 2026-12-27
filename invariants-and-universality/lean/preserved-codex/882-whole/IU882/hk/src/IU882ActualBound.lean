import IU882DirectEmbedding
import IU882CategoryFubini
open IU823FO IU16410 Classical
noncomputable section
namespace IU882
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500

/-- The two fixed factors and the injection are constructed first.
For every third factor on Q we get one actual U on D. It strictly
dominates Martin, the category family and every commuting quotient
of that factor. All tests and all maps range over the given model. -/
theorem uniform_extension (ad : AD M) :
    ∃ L K V j, Ultra M (Deg M) L ∧ Martin M L ∧ CategoryQ M K ∧ Commutes M K ∧
      Ultra M (Q M) V ∧ Projects M (Q M) V (Deg M) L ∧
      Maps M (Q M) (Deg M) j ∧ inj M (Q M) j ∧
      ∀ R, Ultra M (Q M) R → ∃ T U, Ultra M (Three M) T ∧
        (∀ A, M.sub A (Three M) → (M.mem A T ↔ Test M V K R A)) ∧
        Ultra M (Deg M) U ∧ Projects M (Three M) T (Deg M) U ∧
        Projects M (Deg M) U (Three M) T ∧
        Strict M (Deg M) U (Deg M) L ∧
        (∀ a : Real M, ∃ W, Cat a W ∧ Strict M (Deg M) U (Deg M) W) ∧
        Projects M (Deg M) U (Q M) R ∧
        ∀ X W, Ultra M X W → Commutes M W → Projects M (Q M) R X W →
          Strict M (Deg M) U X W := by
  obtain ⟨L,m,l⟩ := martins_law ad
  obtain ⟨K,k,c⟩ := Baire.category_fubini ad
  obtain ⟨V,v,p⟩ := Ray.cjmst ad L m l
  obtain ⟨_,_,j,_,_,_,i,e,_⟩ := Direct.coded_carrier M
  refine ⟨L,K,V,j,m,l,k,c,v,p,i,e,fun R r => ?_⟩
  obtain ⟨T,t,d,a,b,g⟩ := marginals v k.1 r
  obtain ⟨U,u,f,q,carry⟩ := relocate t i e
  have y := a.trans p
  have stop := category_obstruction ad m l v p k c r t d
  have lift {X W} (h : Ultra M X W) (w : Commutes M W) (z : Projects M (Three M) T X W) :
      Strict M (Deg M) U X W :=
    carry X W ⟨h,z,fun back => martin_asymmetric m l (w.image h m (back.trans y))⟩
  refine ⟨T,U,t,d,u,f,q,carry _ _ ⟨m,y,stop⟩,fun x => ?_,q.trans g,fun _ _ h w z =>
    lift h w (g.trans z)⟩
  obtain ⟨W,h,w,z⟩ := cat_image k x
  exact ⟨W,w,lift h (c.image k.1 h z) (b.trans z)⟩

/-- An unconditional joint witness for the first two families. -/
theorem strict_martin_category (ad : AD M) :
    ∃ U, Ultra M (Deg M) U ∧
      (∃ L, Martin M L ∧ Strict M (Deg M) U (Deg M) L) ∧
      ∀ a : Real M, ∃ W, Cat a W ∧ Strict M (Deg M) U (Deg M) W := by
  obtain ⟨L,K,_,_,_,l,k,_,_,_,_,_,h⟩ := uniform_extension ad
  obtain ⟨_,U,_,_,u,_,_,a,b,_⟩ := h K k.1
  exact ⟨U,u,⟨L,l,a⟩,b⟩
end IU882
