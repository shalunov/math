import IU611Cells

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

theorem newGrid (sub : M.sub a c) (co : Conditions M u a s)
    (prod : Product M c c v) : ∃ g, Grid M v s g ∧ M.sub g (M.power v) := by
  let P := fun w => ∃ p q, M.mem p s ∧ M.mem q s ∧ Link M v p q ∧ Product M p q w
  obtain ⟨g,w⟩ := separate (M.power v) (P:=P) (by unfold P Link Product;repeat' foStep)
  refine ⟨_,fun _ => (w _).trans (and_iff_right_of_imp ?_),fun _ m => ((w _).mp m).1⟩
  rintro ⟨_,_,hp,hq,_,e⟩
  exact (z.power_spec ..).mpr (productSub e prod (within sub co hp) (within sub co hq))

theorem freeInequivalence (ad : ADPlus M) (hc : Cantor M c) (e : EquivalenceOn M c r)
    (code : ReadsGraph M c r u d t l f n)
    (ha : M.isTrans a) (hu : Inner M a u) {C R A S G V U : (model ha).obj}
    (rest : Restricts (inc ha) c r C R) (cl : LocalClosure (inc ha) C)
    (v0 : Product (model ha) C C V)
    (ou : @OD (model ha) (modelZF ha) U U ⟨u,hu⟩)
    (od : @OD (model ha) (modelZF ha) U U R)
    (bad : ∀ x, (model ha).mem x A → (model ha).mem x C ∧ @NoCell (model ha) (modelZF ha) U C R x)
    (cond : @Conditions (model ha) (modelZF ha) U A S)
    (grid : Grid (model ha) V S G)
    {a' : (model ha).obj → Prop} (m : Meets (model ha) G a') (tr : Traceable (inc ha) G a')
    (hx : M.mem x c) (hy : M.mem y c) (read : Records (inc ha) G a' x y) : ¬ M.atPair r x y := by
  obtain ⟨bank,name⟩ := packetName code hc ha hu rest G
  intro eq
  obtain ⟨W,hw,_,pos⟩ := (name _ m tr _ _ hx hy read).mpr eq
  let N := model ha
  haveI : ZF N := modelZF ha
  obtain ⟨eqv,ov⟩ := allOD rest.1 U v0
  obtain ⟨P,Q,hp,hq,link,prod⟩ := (grid _).mp hw
  obtain ⟨B,partners,ob,neg⟩ := cellPanel bad v0 od cond hp
  obtain ⟨T,corr⟩ := conditionsExist (M:=N) U B
  have k : Frame3 N C V U A S P B T G :=
    ⟨rest.1,eqv,ov,fun _ w => (bad _ w).1,cond,hp,partners,corr,grid⟩
  obtain ⟨H,a',x,y,v,m,h,tr,hb,hit,sides,hx,hy,hv,lx,ly,xy⟩ :=
    attackTriple ad.dc hc cl k ob hq link prod
  have l := k.projectSide tr false
  have q := k.projectSide tr true
  have rv := (name _ (l.meets m) (l.traced h) _ _ hx hv lx).mp ⟨W,hw,sides false,pos⟩
  have sv := (name _ (q.meets m) (q.traced h) _ _ hy hv ly).mp ⟨W,hw,sides true,pos⟩
  have p := k.projectPair tr
  exact (correlatedTruth code hc ha hu ou rest partners.pairs corr hb neg
    (p.meets m) (p.traced h) hit hx hy xy).mp
    (e.2.2.2 _ _ _ hx hv hy rv (e.2.2.1 _ _ hy hv sv))


end IU611.Fusion
