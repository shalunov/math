import IU11121RayRectangles
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

theorem recurrent_exists (V : ZFCModel.{0}) : ∃ r, Recurrent V r := by
  obtain ⟨j,pr⟩ := V.cartesian V.two V.omega
  obtain ⟨l,ml,il⟩ := pair_map pr
  obtain ⟨T,hT⟩ := V.relate V.omega V.two (push l (V.env j))
    (fun z => ∀ a, V.mem a (z 3) → V.atPair (z 2) a (z 0) →
      ∀ v n, a = V.ordered v n → z 1 = v) (by sets16410)
  obtain ⟨r,mr,ev⟩ := select hT (by
    intro i hi
    by_cases h : ∃ a, V.mem a j ∧ V.atPair l a i
    · obtain ⟨a,ha,ia⟩ := h
      obtain ⟨v,n,hv,_,eq⟩ := (pr _).mp ha
      refine ⟨v,hv,?_⟩
      intro d hd di w m dm
      have e := il a d ha hd ((map_at ml ia).trans (map_at ml di).symm)
      exact (ordered_inj (M := V) (eq.symm.trans (e.trans dm))).1
    exact ⟨_,(Forcing.two_iff V.laws _).mpr (.inl rfl),fun a ha ai => (h ⟨a,ha,ai⟩).elim⟩)
  refine ⟨r,mr,?_⟩
  intro v n hv hn
  obtain ⟨s,ms,is,sv⟩ := track_injection pr ml il hv
  have pick : ∃ i, V.mem i V.omega ∧ ¬ V.mem (V.app s i) n := by
    by_contra no
    apply smaller V.omega_card hn
    exact ⟨s,⟨ms.1,fun i hi => ⟨by_contra fun h => no ⟨i,hi,h⟩,(ms.2 _ hi).2⟩⟩,is⟩
  obtain ⟨i,hi,ni⟩ := pick
  have val := ev _ (ms.2 _ hi).1
  have jv := (pr (V.ordered v i)).mpr ⟨v,i,hv,hi,rfl⟩
  refine ⟨_,(ms.2 _ hi).1,ni,val _ jv ?_ _ _ rfl⟩
  change V.atPair l (V.ordered v i) (V.app s i)
  rw [sv _ hi]
  exact (ml.2 _ jv).2

/-- Same-model construction with pointwise ray rectangle evaluation.
No quantifier here ranges over arbitrary new Borel codes in W. -/
def Evaluated {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k) :=
  ∃ F c f, Construction V k R.bits R.space R.events c f R.ν ∧ ArrayBit R F ∧
  ∃ j x b c' f' g l H i d μ t u z ρ, Construction V V.two j x b c' f' g ∧
    V.Map l j V.omega ∧ V.InjOn l j ∧ PairTests R F j x b g l H ∧
    PlaneSample V j x b g i d μ t u z ρ ∧ RectangleLaw V d μ ρ ∧
    DistinctLaw R j x b z H u ρ ∧ PlaneCodes R j x b g z H u ρ ∧
    ∃ I D ν X Y S T, RealPair R F l I D ν X Y ∧ PartialGraph W (R.old k) I X Y S T ∧
    ∃ y b₀ c₀ f₀ g₀ r y' B C E G L, Data V V.omega y b₀ c₀ f₀ g₀ ∧ Ranks V y b₀ g₀ r ∧
      Distribution V y b₀ g₀ r i d μ ∧ IndependentPlane V j x b g y r i d μ t u z ρ ∧
      Data W W.omega y' B C E G ∧ Ranks W y' B G L ∧ Distribution W y' B G L I D ν ∧
      (∃ a, Recurrent V a) ∧ RayBox R j x b z H i d u ρ r I D X Y L

theorem PairConstruction.evaluates {W : ZFCModel.{0}} {R : RandomOver V W k}
    (pc : PairConstruction R) : Evaluated R := by
  obtain ⟨F,c,f,old,arr,j,x,b,c',f',g,l,H,i,d,μ,t,u,z,ρ,P,ml,il,pt,ps,rect,dist,codes,
    I,D,ν,X,Y,S,T,pair,gr⟩ := pc
  refine ⟨F,c,f,old,arr,j,x,b,c',f',g,l,H,i,d,μ,t,u,z,ρ,P,ml,il,pt,ps,rect,dist,codes,
    I,D,ν,X,Y,S,T,pair,gr,?_⟩
  obtain ⟨y,b₀,c₀,f₀,g₀,r,Q,rank,unit,lb,ds,pl⟩ := ps
  obtain ⟨lw,y',B,C,E,G,L,dw,rw',uw,ds',hx,hy⟩ := pair
  exact ⟨y,b₀,c₀,f₀,g₀,r,y',B,C,E,G,L,Q,rank,ds,pl,dw,rw',ds',recurrent_exists V,
    ray_boxes R old.asData P.asData Q dw arr pt rank unit lb pl rect rw' uw lw hx hy⟩

theorem evaluated_pairs (V : ZFCModel.{0}) [Countable V.obj] (k : V.obj) :
    ∃ W : ZFCModel.{0}, Countable W.obj ∧ ∃ R : RandomOver V W k, Evaluated R := by
  obtain ⟨W,h,R,pc⟩ := random_pairs V k
  exact ⟨W,h,R,pc.evaluates⟩

theorem evaluated_ground (cons : ConZFC) :
    ∃ V : ZFCModel.{0}, Countable V.obj ∧
      (V.InfiniteCard V.omega ∧ ¬ V.AtMost V.omegaOne V.omega) ∧
      (V.InfiniteCard V.omegaOne ∧ ¬ V.AtMost V.omegaTwo V.omegaOne) ∧
      ∀ k, ∃ W : ZFCModel.{0}, Countable W.obj ∧ ∃ R : RandomOver V W k, Evaluated R := by
  obtain ⟨V,h,_,⟨o,big,_⟩,i,large,_⟩ := paired_ground cons
  exact ⟨V,h,⟨o,big⟩,⟨i,large⟩,evaluated_pairs V⟩

end
end IU11121.ProductSpace
