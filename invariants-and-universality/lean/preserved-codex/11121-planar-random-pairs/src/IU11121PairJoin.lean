import IU11121PlaneIndependence
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

theorem Construction.asData (h : Construction V k j x b c f g) : Data V j x b c f g :=
  ⟨h.2.1,h.2.2.2.1,h.2.2.2.2.2.1⟩

/-- The ground law, filter tests and in-extension graph are attached to
the same product, the same bit array and the same row embedding. -/
def PairConstruction {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k) :=
  ∃ F c f, Construction V k R.bits R.space R.events c f R.ν ∧ ArrayBit R F ∧
  ∃ j x b c' f' g l H i d μ t u z ρ, Construction V V.two j x b c' f' g ∧
    V.Map l j V.omega ∧ V.InjOn l j ∧ PairTests R F j x b g l H ∧
    PlaneSample V j x b g i d μ t u z ρ ∧ RectangleLaw V d μ ρ ∧
    DistinctLaw R j x b z H u ρ ∧ PlaneCodes R j x b g z H u ρ ∧
    ∃ I D ν X Y S T, RealPair R F l I D ν X Y ∧ PartialGraph W (R.old k) I X Y S T

theorem pair_construction {W : ZFCModel.{0}} (R : RandomOver V W k) {F' : W.obj}
    (old : Construction V k R.bits R.space R.events c f R.ν) (arr : ArrayBit R F') :
    PairConstruction R := by
  obtain ⟨j,x,b,c',f',g,P⟩ := internal_product V V.two
  obtain ⟨l,ml,il⟩ := pair_map P.1
  obtain ⟨H,pt⟩ := all_blocks P.asData R old.asData arr ml il
  obtain ⟨y,B,C,E,G,r,i,d,μ,Q,rank,unit,lb,dist,_⟩ := binary_lebesgue V
  obtain ⟨t,u,z,ρ,law⟩ := plane_law P.asData Q dist P.complete rank
  have ps : PlaneSample V j x b g i d μ t u z ρ := ⟨y,B,C,E,G,r,Q,rank,unit,lb,dist,law⟩
  refine ⟨F',c,f,old,arr,j,x,b,c',f',g,l,H,i,d,μ,t,u,z,ρ,P,ml,il,pt,ps,
    rectangle_law P.asData ps,distinct_law R old.asData P.asData pt ps,read_plane R pt ps,?_⟩
  obtain ⟨I,D,ν,X,Y,pair⟩ := realize_both R old.asData arr P.1 ml il
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hx,hy⟩ := pair.2
  obtain ⟨S,T,gr⟩ := pair_graph (V := W) hx.1 hx.2.1 hy.1 hy.2.1
  exact ⟨I,D,ν,X,Y,S,T,pair,gr⟩

def PairedExtension (V : ZFCModel.{0}) (k : V.obj) :=
  ∃ W : ZFCModel.{0}, Countable W.obj ∧ ∃ R : RandomOver V W k, PairConstruction R

theorem random_pairs (V : ZFCModel.{0}) [Countable V.obj] (k : V.obj) :
    PairedExtension V k := by
  obtain ⟨j,x,b,c,f,g,h,_,W,cw,R,ej,ex,eb,eg,F,mF,ev,_⟩ := random_product V k
  have old : Construction V k R.bits R.space R.events c f R.ν := by rwa [ej,ex,eb,eg]
  have arr : ArrayBit R F := by
    unfold ArrayBit
    rw [ej,ex]
    exact ⟨mF,ev⟩
  exact ⟨W,cw,R,pair_construction R old arr⟩

theorem paired_ground (cons : ConZFC) :
    ∃ V : ZFCModel.{0}, Countable V.obj ∧ (∀ k, PairedExtension V k) ∧
      (V.InfiniteCard V.omega ∧ ¬ V.AtMost V.omegaOne V.omega ∧ PairedExtension V V.omegaOne) ∧
      V.InfiniteCard V.omegaOne ∧ ¬ V.AtMost V.omegaTwo V.omegaOne ∧ PairedExtension V V.omegaTwo := by
  obtain ⟨V,h,_⟩ := random_ground cons
  exact ⟨V,h,random_pairs V,⟨⟨V.omega_card,.inl rfl⟩,
    smaller V.laws.omegaOne_spec.1 V.laws.omegaOne_spec.2.1,random_pairs V V.omegaOne⟩,
    ⟨V.laws.omegaOne_spec.1,.inr V.laws.omegaOne_spec.2.1⟩,
    smaller V.laws.omegaTwo_spec.1 V.laws.omegaTwo_spec.2.1,random_pairs V V.omegaTwo⟩

end
end IU11121.ProductSpace
