import IU611RegionOD

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

variable {d' t' l' f' n' : M.obj}
structure DoubleCode (M : Sets.{u}) [ZF M] (c r k u v w : M.obj) : Prop where
  ad : ADPlus M
  hc : Cantor M c
  er : EquivalenceOn M c r
  ek : EquivalenceOn M c k
  root : ∃ d t l f n, ReadsGraph M c r u d t l f n
  point : ∃ d t l f n, ReadsGraph M c k v d t l f n
  tag : Tag M u v w
  nr : ¬ Reduction M c r
  nv : ¬ VerticalMap M c r k

theorem DoubleCode.cell (a0 : DoubleCode M c r k u v w)
    {o : Tape M} (s : Seed M w (IU823FO.degree o) a)
    (hu : Inner M a u) (hv : Inner M a v) {C R K X Z : (model s.2.1).obj}
    (rest : Restricts (inc s.2.1) c r C R) (rk : Restricts (inc s.2.1) c k C K)
    (mx : (model s.2.1).mem X C) (xz : (model s.2.1).mem X Z)
    (sub : (model s.2.1).sub Z C)
    (same : ∀ x y, (model s.2.1).mem x Z → (model s.2.1).mem y Z → (model s.2.1).atPair R x y) :
    let N := model s.2.1
    let U := N.ordered (N.ordered ⟨u,hu⟩ ⟨v,hv⟩) Z
    ∃ B, @OD N (modelZF s.2.1) U U B ∧ N.sub B C ∧ N.mem X B ∧
      ∀ Y, N.mem Y B → N.atPair K X Y := by
  let N := model s.2.1
  let U := N.ordered (N.ordered ⟨u,hu⟩ ⟨v,hv⟩) Z
  haveI : ZF N := modelZF _
  obtain ⟨_,_,_,_,_,code⟩ := a0.root
  obtain ⟨_,_,_,_,_,key⟩ := a0.point
  obtain ⟨uv,oz⟩ := splitOD (M:=N) (show OD N U U (N.ordered (N.ordered ⟨u,hu⟩ ⟨v,hv⟩) Z) from leftOD U U)
  obtain ⟨ou,ov⟩ := splitOD uv
  obtain ⟨_,_,_,_,_,read,_⟩ := key.restrict s.2.1 hv rk
  have ok := relationOD rk.1 rk.2.1 read ov
  obtain ⟨b,bad,ob⟩ := cellsExist rk.1 ok
  obtain ⟨A,oa,cap⟩ := meetOD oz ob
  apply Classical.byContradiction
  intro h
  have no : NoCell N U C K X := fun B ob sub y =>
    Classical.byContradiction fun no => h ⟨B,ob,sub,y,fun _ w =>
      Classical.byContradiction fun ne => no ⟨_,w,ne⟩⟩
  have cl := localClosure a0.ad.ad a0.tag.ord s rest.1
  have xa := (cap _).mpr ⟨xz,(bad _).mpr ⟨mx,no⟩⟩
  exact (regionalMap a0.ad a0.hc a0.er a0.ek code key s.2.1 hu hv rest rk cl ou ov ok oa xa
    (fun _ m => ⟨sub _ ((cap _).mp m).1,((bad _).mp ((cap _).mp m).2).2⟩)
    (fun _ _ m n => same _ _ ((cap _).mp m).1 ((cap _).mp n).1)).elim a0.nr a0.nv

end IU611.Fusion
