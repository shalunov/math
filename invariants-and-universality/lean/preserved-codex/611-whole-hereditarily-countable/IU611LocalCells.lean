import IU611FreeGrid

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
theorem missingCell (ad : ADPlus M) (hc : Cantor M c) (eqv : EquivalenceOn M c r)
    (code : ReadsGraph M c r u d t l f n)
    (ha : M.isTrans a) (hu : Inner M a u) {C R X : (model ha).obj}
    (rest : Restricts (inc ha) c r C R) (cl : LocalClosure (inc ha) C)
    (od : @OD (model ha) (modelZF ha) ⟨u,hu⟩ ⟨u,hu⟩ R)
    (mx : (model ha).mem X C) (no : @NoCell (model ha) (modelZF ha) ⟨u,hu⟩ C R X) :
    Narrow M c r := by
  let N := model ha
  let J := inc ha
  let U : N.obj := ⟨u,hu⟩
  haveI : ZF N := modelZF ha
  obtain ⟨A,bad,oa⟩ := cellsExist rest.1 od
  have xa := (bad _).mpr ⟨mx,no⟩
  have sub : N.sub A C := fun _ m => ((bad _).mp m).1
  obtain ⟨S,single⟩ := conditionsExist U A
  obtain ⟨V,prod⟩ := productExists C C
  obtain ⟨eqn,ov⟩ := allOD rest.1 U prod
  obtain ⟨G,grid,sg⟩ := newGrid sub single prod
  obtain ⟨D,gd,gs⟩ := allDenseExists G
  have gsmall := SmallUp.sub J (cl.2.1 _ (cl.2.2 _ _ cl.1 prod)) sg
  have sd := SmallUp.sub J (cl.2.1 _ gsmall) gs
  obtain ⟨B,sq⟩ := productExists A A
  obtain ⟨T,pair⟩ := conditionsExist U B
  have w : World N C V A U S G B T := ⟨rest.1,eqn,sub,single,grid,sq,pair⟩
  have inside : M.sub (J.up A) c := by
    intro x hx
    obtain ⟨_,m,rfl⟩ := (J.members _ _).mp hx
    exact (rest.2.2.1 _).mp (w.inside _ m)
  obtain ⟨H,td,ht⟩ := allDenseExists T
  have sb := cl.2.2 _ _ (SmallUp.sub J cl.1 w.inside) sq
  have st : SmallUp J T := SmallUp.sub J (cl.2.1 _ sb)
    (fun _ v => (ZF.power_spec ..).mpr (((pair _).mp v).1))
  have sh := SmallUp.sub J (cl.2.1 _ st) ht
  obtain ⟨d,dd⟩ := scheduleExists ad.dc hc gd sd
  obtain ⟨e,de⟩ := scheduleExists ad.dc hc td sh
  have full : ∀ i, N.mem i N.omega → FullAt J i := fun _ i => fullLocal ha i
  obtain ⟨h,seq⟩ := sequenceExists ad.dc hc w ov oa xa cl full gd td dd.1 de.1
  obtain ⟨g,map,out⟩ := branchMap seq full w hc td de inside
  have sep {x y} (hx : M.mem x c) (hy : M.mem y c) (often : Often M x y) :
      ¬ M.atPair r (M.app g x) (M.app g y) := by
    have m := splitMeets seq full w gd dd often
    have read := readBranch seq full hc inside (map.2 _ hx).1 (map.2 _ hy).1
      (out x hx) (out y hy) (o:=false) (by intro l;contradiction) w.cantor w.gridLive
      (fun _ => decideGrid w.cantor w.inside w.single w.grid) m
    exact freeInequivalence ad hc eqv code ha hu rest cl prod (leftOD ..) od (fun _ => (bad _).mp) single grid m (traceFollow ..)
      (map.2 _ hx).1 (map.2 _ hy).1 read
  refine ⟨g,map,?_⟩
  intro x y hx hy rel
  apply Classical.byContradiction
  intro no
  rcases oftenOf ((hc _).mp hx) ((hc _).mp hy) no with left|right
  · exact sep hx hy left rel
  exact sep hy hx right (eqv.2.2.1 _ _ (map.2 _ hx).1 (map.2 _ hy).1 rel)

theorem localCells (ad : ADPlus M) (hc : Cantor M c)
    (code : ReadsGraph M c r u d b l f n)
    (sm : M.AtMost t M.omega) (m : M.Map p c t) (k : Kernel M c p r)
    {o : Tape M} (s : Seed M u (IU823FO.degree o) a)
    {C R X : (model s.2.1).obj} (rest : Restricts (inc s.2.1) c r C R)
    (mx : (model s.2.1).mem X C) :
    ∃ B, @OD (model s.2.1) (modelZF s.2.1) ⟨u,s.param⟩ ⟨u,s.param⟩ B ∧
      (model s.2.1).sub B C ∧ (model s.2.1).mem X B ∧
      ∀ Y, (model s.2.1).mem Y B → (model s.2.1).atPair R X Y := by
  haveI : ZF (model s.2.1) := modelZF _
  obtain ⟨_,_,_,_,_,read,_⟩ := code.restrict s.2.1 s.param rest
  obtain ⟨_,od⟩ := read.defines rest.1 rest.2.1
  apply Classical.byContradiction
  intro h
  apply noNarrow ad.ad hc sm m k
  apply missingCell ad hc k.equiv code s.2.1 s.param rest (localClosure ad.ad code.1.1 s rest.1) od mx
  intro B ob sub y
  exact Classical.byContradiction fun no => h ⟨B,ob,sub,y,fun _ w =>
    Classical.byContradiction fun ne => no ⟨_,w,ne⟩⟩

end IU611.Fusion
