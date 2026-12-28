import IU4102LockedSpace
import IU4102OrbitWindows
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W I z o N X p u v e k i j l c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁
  h U₀ U D₀ D₂ P Q D A B Z n b d x s t y g M F V₂ V₃ c₂ p₁ p₃ q₃ q₁ z₀ : V}
variable {priv₀ local₀ local₂ : Prop}

theorem PhysicalChart.belowLimit (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (ax : A ∈ X) (bx : B ∈ X)
    (lim : ∀ d, d ∈ w → ∃ Y Z, Y ∈ X ∧ Z ∈ X ∧
      Near w I z o N d Y A ∧ Near w I z o N d Z B ∧ RawBelow Y Z l) : RawBelow A B l := by
  intro r rl f
  by_cases ra : r ∈ a
  · apply chart.equalAtLimit H hw num bank ra ax bx _ f
    intro d dw
    obtain ⟨Y,Z,yx,zx,ny,nz,lo⟩ := lim d dw
    exact ⟨Y,Z,yx,zx,ny,nz,lo _ rl⟩
  exact iff_of_false (fun h => ra (typed ((chart.space _).mp ax).family h).1)
    (fun h => ra (typed ((chart.space _).mp bx).family h).1)

set_option maxHeartbeats 1500000 in
theorem LockedSpace.limit (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (chart : PhysicalChart w a I z o N X p) (prod : StreamProduct w u v)
    (full : OpenTypedChart w a I z o N X k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ V₀ V₁)
    (dx : D₀ ∈ X) (mx : D₂ ∈ X)
    (read : ∀ R, val Q U₀ R → TreeAction w a L W R)
    (spec : LockedSpace w a L W N u v p V₀ V₁ j l D₀ D₂ U₀ Q P)
    (xs : val u x s) (ps : Passes w D s)
    (limit : ∀ d, d ∈ w → ∃ y, y ∈ P ∧ SameWord y x d) :
    TwoMeetsBelow w a L W l j V₀ V₁ D D₀ D₂ := by
  have gx := (typed prod.fst xs).1
  obtain ⟨t,xt⟩ := total prod.snd gx
  obtain ⟨y,ty⟩ := total prod.fst (typed prod.snd xt).2
  obtain ⟨b,tb⟩ := total prod.snd (typed prod.snd xt).2
  obtain ⟨A,sa⟩ := total full.graphs.1 (typed prod.fst xs).2
  obtain ⟨B,sb⟩ := total full.graphs.2 (typed prod.fst xs).2
  obtain ⟨Z,yz⟩ := total chart.fn (typed prod.fst ty).2
  obtain ⟨g,bg⟩ := total prod.fst (typed prod.snd tb).2
  obtain ⟨f,bf⟩ := total prod.snd (typed prod.snd tb).2
  have zx := (typed chart.fn yz).2
  have hw := trees.nats
  have raw := (chart.space _).mp mx
  have near (d : V) (dw : d ∈ w) : ∃ A' B' Z' b', A' ∈ X ∧ B' ∈ X ∧ Z' ∈ X ∧
      Near w I z o N d A' A ∧ Near w I z o N d B' B ∧ Near w I z o N d Z' Z ∧
      RawBelow D₀ A' l ∧ RawBelow Z' B' j ∧ SameWord b' b d ∧ PackedSide w a L W N u v D₂ Z' b' := by
    obtain ⟨x',xp,eq⟩ := limit _ dw
    obtain ⟨_,s',t',y',b',A',B',Z',U,xs',xt',ty',tb',sa',sb',yz',a',b'',act,mv,q⟩ :=
      (spec _).mp xp
    obtain ⟨ss,tt⟩ := (prod.prefixEq _ _ _ _ _ _ _ xs' xt' xs xt dw).mp eq
    obtain ⟨yy,bb⟩ := (prod.prefixEq _ _ _ _ _ _ _ ty' tb' ty tb dw).mp tt
    obtain ⟨one,two⟩ := full.keep _ _ _ _ _ _ _ sa' sb' sa sb dw ss
    exact ⟨A',B',Z',b',(typed full.graphs.1 sa').2,(typed full.graphs.2 sb').2,
      (typed chart.fn yz').2,one,two,
      (chart.openCylinder H hw num bank yz' zx d).mpr ⟨y,yz,yy⟩,a',b'',bb,U,read _ q,act,mv⟩
  have cluster : OrbitCluster w a L W I z o N D₂ Z g f := by
    intro d dw
    obtain ⟨_,_,_,_,_,_,z',_,_,c,_,_,bb,pack⟩ := near _ dw
    exact pack.lift prod raw ((chart.space _).mp z') bg bf dw bb c
  refine ⟨s,D₀,Z,A,B,ps,sa,sb,Reindexed.refl H trees ((chart.space _).mp dx),
    cluster.reindex H trees num bank chart raw zx (typed prod.fst bg).2 (typed prod.snd bf).2,
    chart.belowLimit H hw num bank dx (typed full.graphs.1 sa).2 ?_,
    chart.belowLimit H hw num bank zx (typed full.graphs.2 sb).2 ?_⟩
  · intro d dw
    obtain ⟨A',_,_,_,ax,_,_,ca,_,_,low,_⟩ := near _ dw
    refine ⟨D₀,A',dx,ax,?_,ca,low⟩
    intro _ _ _ _ _ _ _ _ m n
    cases ((chart.space _).mp dx).cellUnique m n
    exact ⟨Iff.rfl,fun _ _ => Iff.rfl⟩
  intro d dw
  obtain ⟨_,B',Z',_,_,bx,zx',_,cb,cz,_,low,_⟩ := near _ dw
  exact ⟨Z',B',zx',bx,cz,cb,low⟩

#print axioms PhysicalChart.belowLimit
#print axioms LockedSpace.limit
end IU4102.Native
