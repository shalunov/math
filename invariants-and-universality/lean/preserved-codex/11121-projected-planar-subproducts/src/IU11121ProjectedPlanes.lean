import IU11121GraphQuotient
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

open IU11121.Extension IU11121.Forcing IU16410.CohenRealization

def ProjectedPlanes {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k) :=
  ∀ i b p d a, BorelI W.toSets i b → Product W.toSets i b i b p d → W.mem a d →
    ∃ Q U n s T A B D J C f, ProdSet V.toSets V.omega V.omega Q ∧ ProdSet V.toSets V.omega Q U ∧
      V.mem n V.omega ∧ CommonBits R s Q U T A B D J C ∧
      PlaneCode W i a (R.old Q) (R.old U) (R.old n) T A B D J C ∧ W.Map f i b ∧
      (∀ x, W.mem x i → SectionAt W.toSets i a x (W.app f x) ∧
        ∀ y, W.mem y (W.app f x) ↔ W.mem y i ∧ ReadsAt W (R.old Q) (R.old n) T A B D J C x y) ∧
      CodeProjection R s Q U n i a T A B D J C ∧
      ∀ x y, W.mem x i → W.mem y i → PointProjection R s Q U n a T A B D J C x y

theorem projections {W : ZFCModel.{0}} {R : RandomOver V W k}
    (avail : Restrictable R) (all : CodeSupport R) : ProjectedPlanes R := by
  intro i b p d a bi prod ha
  obtain ⟨Q,U,n,s,T,A,B,D,J,C,f,sq,cube,mn,h,code,mf,ev⟩ :=
    support_planes R all i b p d a bi prod ha
  exact ⟨Q,U,n,s,T,A,B,D,J,C,f,sq,cube,mn,h,code,mf,ev,
    project_code avail sq cube bi.1 h code,fun _ _ => project_point avail all sq cube bi.1 h code⟩

/-- The same rank array, partial graph and plane law exhibit all the
independence assertions. The last quantifier tests *every* supported
restriction against each ground planar observation of each omitted row. -/
def PairStage {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k) :=
  Evaluated R ∧ CodeSupport R ∧ Restrictable R ∧ ProjectedPlanes R ∧
    ∃ F j x b g l H i d μ t u z ρ I B ν X Y S T,
      ArrayBit R F ∧ PairTests R F j x b g l H ∧ PlaneSample V j x b g i d μ t u z ρ ∧
      PlaneCodes R j x b g z H u ρ ∧ RealPair R F l I B ν X Y ∧
      PartialGraph W (R.old k) I X Y S T ∧ Atomless W.toSets I ν ∧
      ∀ (a : V.obj) (W' : ZFCModel.{0}) (R' : RandomOver V W' a) p,
        Subproduct R R' p → FreshLaw R R' p j x b z H u ρ

theorem projected_stage (old : Construction V k j x b c f g)
    (P : Presentation (randomOrder V.laws old.complete.2.2.2.1))
    {G : Set V.obj} (gen : Generic (randomOrder V.laws old.complete.2.2.2.1) G) :
    PairStage (randomOver old.complete P gen) := by
  let R := randomOver old.complete P gen
  obtain ⟨F,mF,read,_⟩ := internal_array old.complete P gen
  have array : ArrayBit R F := ⟨mF,fun i y hi hy => (read i y hi hy).trans
    (exists_congr fun D => and_congr (in_filter P gen D).symm Iff.rfl)⟩
  have evaluation := (pair_construction R old array).evaluates
  have all : CodeSupport R := bank_support old.complete P gen
  have avail : Restrictable R := fun _ => subextension old P gen
  refine ⟨evaluation,all,avail,projections avail all,?_⟩
  obtain ⟨F',_,_,_,arr,j',x',b',_,_,g',l,H,i,d,μ,t,u,z,ρ,pr,_,_,pt,ps,_,_,pc,
    I,B,ν,X,Y,S,T,pair,graph,_⟩ := evaluation
  exact ⟨F',j',x',b',g',l,H,i,d,μ,t,u,z,ρ,I,B,ν,X,Y,S,T,arr,pt,ps,pc,pair,graph,
    pair_atomless pair,fun _ _ _ _ sp => fresh_law sp old.asData pr.asData pt ps⟩

end
end IU11121.Spectra
