import IU11122BadBudgetWindows

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

variable (fair : FairProduct V.toSets k j x b μ)
    (P : Presentation (randomOrder V.laws fair.2.2.2.1)) {G₀ : Set V.obj}
    (gen : Generic (randomOrder V.laws fair.2.2.2.1) G₀)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen
variable {τ : V.obj}

theorem generic_budget_valid {J' H' R' D' h' : (𝓔).obj}
    (cat : OpenCatalog V J) (len : LengthGraph V J h)
    (fresh : OpenCatalog 𝓔 J') (tight : TightRecipes 𝓔 J' H' R' D' h' (ι Z))
    (rq : RecipeQueries V J I T q) (gp : p ∈ G₀) (bank : Bank fair P p τ q f)
    (mw : (𝓔).Map (gen.name τ) (ι I) J')
    (rows : ∀ i j, (𝓔).mem i (𝓔).omega → (𝓔).mem j (𝓔).omega →
      (𝓔).app (gen.name τ) ((𝓔).ordered i j) = (𝓔).app ((𝓔).app D' i) j)
    (sw : V.sub W V.omega) (fire : ∀ i, V.mem i W → V.app f i ∈ G₀) :
    ¬ BudgetViolation V q J h W := by
  have atq {i n m a} (mi : V.mem i W) (e : QueryAt V q i n m a) :=
    map_at mw ((query_truth fair P gen rq bank gp (sw _ mi) e).mp (fire _ mi))
  rintro (⟨i,j,m,n,a,b,mi,mj,e,d,ne⟩|⟨m,l,r,s,u,mn,hm,ml,mr,active,cs,edge,hit⟩)
  · exact ne (check_injective P gen ((atq mi e).symm.trans (atq mj d)))
  let M : N V := ⟨m,mn⟩
  have pos : 0 < M := N.pos.mpr hm
  have mm : (𝓔).mem (ι m) (𝓔).omega := (old_iff P gen _ _).mpr mn
  have mk : (𝓔).mem (ι l) (𝓔).omega := (old_iff P gen _ _).mpr ml
  have md := (tight.1.1 _).mp (tight.1.2.1.2 _ mm).1
  obtain ⟨t,tot,bd⟩ := tight.2.2 (carry P gen M) (carry_pos P gen pos)
  have ts := (raw_length_totals len mr).mp cs
  obtain ⟨_,ms⟩ := ts.1
  obtain ⟨_,mt⟩ := tot.1
  have tr := (check_open_recipe P gen cat fresh mr).1
  have le : (𝓔).sub ((𝓔).app (ι s) (ι l)) ((𝓔).app t (ι l)) := by
    apply padded_comparison fresh tight.2.1 tr md
      (check_length_totals P gen fresh tight.2.1 len mr ts) tot mk
    intro i mi nz
    obtain ⟨v,mv,rfl⟩ := (old_members P gen l _).mp mi
    have nv := V.omega_ord.1 _ ml _ mv
    rw [check_app P gen mr nv] at nz ⊢
    have no : V.app r v ≠ openPad V := by
      intro eq
      rw [eq,check_open_pad] at nz
      exact nz rfl
    obtain ⟨j,mj,en⟩ := active v _ mv (mr.2 _ nv).2 no
    exact (atq mj en).symm.trans (rows _ _ mm ((old_iff P gen _ _).mpr nv))
  apply bd _ _ mk (mt.2 _ mk).2
  apply le
  rw [check_app P gen ms ml,map_at ms edge]
  have eq : ι (V.ordered V.one m) = frac 1 (carry P gen M) := by
    have e : ι (V.ordered V.one m) = (𝓔).ordered (ι V.one) (ι m) := old_ordered P gen _ _
    rw [e,check_tag_one]
    rfl
  rw [← eq]
  exact (old_iff P gen _ _).mpr hit

end
end IU11122
