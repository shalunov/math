import IU882Obstruction
import IU882ConeLaw
open IU16410 IU823FO Classical
noncomputable section
namespace IU882
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

/-- A reusable statement of the two independent obstructions on the original
three-fold product. It neither requests nor supplies a particular injection
or a CJMST witness. -/
theorem strict_product {L V₁ K R}
    (ad : AD M) (m : Ultra M (Deg M) L) (l : Martin M L)
    (u : Ultra M (Q M) V₁) (p : Projects M (Q M) V₁ (Deg M) L)
    (k : CategoryQ M K) (kc : Commutes M K)
    (r : RandomQ M R) (rc : Commutes M R) :
    ∃ T, Ultra M (Three M) T ∧
      (∀ A, M.sub A (Three M) → (M.mem A T ↔ Test M V₁ K R A)) ∧
      Strict M (Three M) T (Deg M) L ∧
      (∀ a : Real M, ∃ W, Cat a W ∧ Strict M (Three M) T (Deg M) W) ∧
      ∀ I b, Initial M I → Maps M I (C M) b →
        ∃ W, ProductLaw M I b W ∧ Strict M (Three M) T (Arrays M I) W := by
  obtain ⟨T,h,t,a,b,c⟩ := marginals u k.1 r.1
  have y := a.trans p
  have block := category_obstruction ad m l u p k kc r.1 h t
  have strict {X W} (w : Ultra M X W) (s : Commutes M W)
      (z : Projects M (Three M) T X W) : Strict M (Three M) T X W :=
    ⟨w,z,fun back => martin_asymmetric m l (s.image w m (back.trans y))⟩
  refine ⟨T,h,t,⟨m,y,block⟩,fun z => ?_,fun I f _ _ => ?_⟩
  · obtain ⟨W,w,q,g⟩ := cat_image k z
    exact ⟨W,q,strict w (kc.image k.1 w g) (b.trans g)⟩
  · obtain ⟨W,w,q,g⟩ := random_image r I f
    exact ⟨W,q,strict w (rc.image r.1 w g) (c.trans g)⟩

/-- Send any law on Q³ along the internal interleaving and a further
injection. This constructs one new law and proves preservation of *all*
strict quotients at once. -/
theorem relocate {T f X} (t : Ultra M (Three M) T) (m : Maps M (Q M) X f)
    (j : inj M (Q M) f) :
    ∃ U, Ultra M X U ∧ Projects M (Three M) T X U ∧ Projects M X U (Three M) T ∧
      ∀ Y W, Strict M (Three M) T Y W → Strict M X U Y W := by
  obtain ⟨a,b,k,_,_,_,left⟩ := identify (M:=M)
  obtain ⟨g,h,e⟩ := compose k m
  have gi : inj M (Three M) g := by
    intro i l hi hl r
    rw [e _ hi,e _ hl] at r
    have eq := j _ _ (k.2 _ hi) (k.2 _ hl) r
    exact (left i hi).symm.trans ((congrArg (read M b) eq).trans (left l hl))
  obtain ⟨U,u,d⟩ := push_along t h
  have hp : Projects M (Three M) T X U := ⟨g,h,d⟩
  have back := reverse_of_inj h gi ((three_spec _).mpr ⟨blank M,blank M,blank M,rfl⟩) d
  exact ⟨U,u,hp,back,fun _ _ s => ⟨s.1,back.trans s.2.1,fun r => s.2.2 (r.trans back)⟩⟩

/-- First open obligation. The degree law L exists by martins_law.
The demanded source on Q and the projection are existential *outputs*. -/
def CJMST (M : Model.{u}) :=
  ∀ L, Ultra M (Deg M) L → Martin M L →
    ∃ V₁, Ultra M (Q M) V₁ ∧ Projects M (Q M) V₁ (Deg M) L

/-- Remaining existence and Fubini obligations, recorded as propositions,
without declaring any inhabitant. -/
def Embedding (M : Model.{u}) :=
  ∃ g, Maps M (C M) (C M) g ∧ Local M g ∧ Reduces M g

def CategoryFubini (M : Model.{u}) := ∃ K, CategoryQ M K ∧ Commutes M K
def RandomFubini (M : Model.{u}) := ∃ R, RandomQ M R ∧ Commutes M R
end IU882
