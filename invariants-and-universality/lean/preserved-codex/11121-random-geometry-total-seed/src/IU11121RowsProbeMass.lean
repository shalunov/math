import IU11121RowsDifference
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem carry_diff (R : RandomOver V W k) (h : Diff V.toSets a b t) :
    Diff W.toSets (R.old a) (R.old b) (R.old t) := by
  intro z
  constructor
  · intro m
    obtain ⟨x,mx,rfl⟩ := (R.membership _ _).mp m
    rw [lift_mem,lift_mem]
    exact (h _).mp mx
  rintro ⟨ma,mb⟩
  obtain ⟨x,mx,rfl⟩ := (R.membership _ _).mp ma
  exact (lift_mem R _ _).mpr ((h _).mpr ⟨mx,mt (lift_mem R _ _).mpr mb⟩)

theorem carry_cap (R : RandomOver V W k) (h : Intersection V.toSets a b t) :
    Intersection W.toSets (R.old a) (R.old b) (R.old t) := by
  intro z
  constructor
  · intro m
    obtain ⟨x,mx,rfl⟩ := (R.membership _ _).mp m
    rw [lift_mem,lift_mem]
    exact (h _).mp mx
  rintro ⟨ma,mb⟩
  obtain ⟨x,mx,rfl⟩ := (R.membership _ _).mp ma
  exact (lift_mem R _ _).mpr ((h _).mpr ⟨mx,(lift_mem R _ _).mp mb⟩)

theorem compare_probe (R : RandomOver V W k) {i' b' μ' : W.obj}
    (lb : Leb V.toSets i b μ) (lb' : Leb W.toSets i' b' μ')
    (sq : ProdSet V.toSets V.omega V.omega Q)
    (mf : V.Map f V.omega Q) (onto : V.Onto f V.omega Q)
    (md : V.mem d V.omega) (s : V.obj) :
    ∃ a a', V.mem a b ∧ W.mem a' b' ∧
      (∀ z, V.mem z i → (V.mem z a ↔ Probe V f d s z)) ∧
      (∀ z, W.mem z i' → (W.mem z a' ↔ Probe W (R.old f) (R.old d) (R.old s) z)) ∧
      R.old (V.app μ a) = W.app μ' a' := by
  obtain ⟨l,dif⟩ := difference V.laws d s
  obtain ⟨v,cap⟩ := intersection V.laws d s
  have fin (x) (sub : V.sub x d) : FiniteSubset V.toSets x V.omega :=
    ⟨fun _ m => V.omega_ord.1 _ md _ (sub _ m),fin_sub (finite_num V md) sub⟩
  obtain ⟨a,a',ma,ma',da,da',ra,ra',ea⟩ :=
    compare_band R lb lb' sq mf onto (fin l (fun _ m => ((dif _).mp m).1)) V.empty
  obtain ⟨e,e',me,me',de,de',re,re',ee⟩ :=
    compare_band R lb lb' sq mf onto (fin v (fun _ m => ((cap _).mp m).1)) V.one
  obtain ⟨u,u',mu,mu',du,du',eq⟩ :=
    lower_difference R lb lb' ma ma' me me' da da' de de' ea ee
  refine ⟨u,u',mu,mu',?_,?_,eq⟩
  · intro z mz
    rw [du,ra _ mz,re _ mz,split_probe mf md dif cap]
  intro z mz
  have map := (lift_map R mf).1
  rw [lift_omega] at map
  have one : R.old V.one = W.one := by unfold Sets.one;rw [lift_succ,lift_empty]
  rw [du',ra' _ mz,re' _ mz,lift_empty,one,
      split_probe map ((old_nat R _).mpr md) (carry_diff R dif) (carry_cap R cap)]

theorem catalog_row (book : Catalog V Q L J D f F) (mj : V.mem j V.omega) :
    ∃ d s t, V.mem d V.omega ∧ V.app F j = V.ordered d (V.ordered s t) := by
  obtain ⟨_,pair,pr,_,_,mF,_⟩ := book
  obtain ⟨d,u,md,mu,e⟩ := (pr _).mp (mF.2 _ mj).1
  obtain ⟨s,t,_,_,rfl⟩ := (pair _).mp mu
  exact ⟨d,s,t,md,e⟩

theorem vertical_test (R : RandomOver V W k) {i' b' μ' : W.obj}
    (lb : Leb V.toSets i b μ) (lb' : Leb W.toSets i' b' μ')
    (sq : ProdSet V.toSets V.omega V.omega Q)
    (book : Catalog V Q L J D f F) (mj : V.mem j V.omega) :
    ∃ a a', V.mem a b ∧ W.mem a' b' ∧
      (∀ z, V.mem z i → (V.mem z a ↔ Window V F f V.one j z z)) ∧
      (∀ z, W.mem z i' → (W.mem z a' ↔ Window W (R.old F) (R.old f) (R.old V.one) (R.old j) z z)) ∧
      R.old (V.app μ a) = W.app μ' a' := by
  obtain ⟨d,s,t,md,row⟩ := catalog_row book mj
  obtain ⟨_,_,_,mf,onto,mF,_⟩ := book
  obtain ⟨a,a',ma,ma',ra,ra',eq⟩ := compare_probe R lb lb' sq mf onto md t
  refine ⟨a,a',ma,ma',?_,?_,eq⟩
  · intro z mz
    rw [ra _ mz,window_iff mF row mj,and_iff_right (fun e => (Forcing.one_ne V.laws e).elim)]
  intro z mz
  rw [ra' _ mz,window_lift R mF row mj,and_iff_right (fun e => (Forcing.one_ne V.laws e).elim)]

theorem planar_test (R : RandomOver V W k) {i' b' μ' p' d' ρ' : W.obj}
    (law : Law V i b μ p d ρ) (law' : Law W i' b' μ' p' d' ρ')
    (sq : ProdSet V.toSets V.omega V.omega Q)
    (book : Catalog V Q L J D f F) (mj : V.mem j V.omega) :
    ∃ a a', V.mem a d ∧ W.mem a' d' ∧
      (∀ x y, V.mem x i → V.mem y i → (V.atPair a x y ↔ Window V F f V.empty j x y)) ∧
      (∀ x y, W.mem x i' → W.mem y i' →
        (W.atPair a' x y ↔ Window W (R.old F) (R.old f) (R.old V.empty) (R.old j) x y)) ∧
      R.old (V.app ρ a) = W.app ρ' a' := by
  obtain ⟨n,s,t,mn,row⟩ := catalog_row book mj
  obtain ⟨_,_,_,mf,onto,mF,_⟩ := book
  obtain ⟨a,a',ma,ma',ra,ra',ea⟩ := compare_probe R law.1 law'.1 sq mf onto mn s
  obtain ⟨e,e',me,me',re,re',ee⟩ := compare_probe R law.1 law'.1 sq mf onto mn t
  obtain ⟨z,c⟩ := V.cartesian a e
  obtain ⟨z',c'⟩ := W.cartesian a' e'
  have mul := law.2.2.2.1 a e z ma me c
  have mul' := law'.2.2.2.1 a' e' z' ma' me' c'
  rw [← ea,← ee] at mul'
  refine ⟨z,z',law.2.1.2.2.1 _ ⟨_,_,ma,me,c⟩,law'.2.1.2.2.1 _ ⟨_,_,ma',me',c'⟩,
    ?_,?_,carry_product R mul mul'⟩
  · intro x y mx my
    unfold Sets.atPair
    rw [prod_mem (V := V) c,ra _ mx,re _ my,window_iff mF row mj]
    simp
  intro x y mx my
  unfold Sets.atPair
  rw [prod_mem (V := W) c',ra' _ mx,re' _ my,window_lift R mF row mj]
  simp

end
end IU11121.Spectra.FreshRows
