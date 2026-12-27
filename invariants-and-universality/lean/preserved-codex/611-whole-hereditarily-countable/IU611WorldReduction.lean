import IU611BranchMap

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

theorem worldReduction (ad : ADPlus M) (hc : Cantor M c) (eqv : EquivalenceOn M c r)
    (code : ReadsGraph M c r u d t l f n)
    (ha : M.isTrans a) (hu : Inner M a u) {C R X Y : (model ha).obj}
    (rest : Restricts (inc ha) c r C R) (cl : LocalClosure (inc ha) C)
    (eqn : EquivalenceOn (model ha) C R)
    (od : @OD (model ha) (modelZF ha) ⟨u,hu⟩ ⟨u,hu⟩ R)
    (prod : @ProductWorld M (model ha) (inc ha) c r C R ⟨u,hu⟩ X Y (modelZF ha)) :
    Reduction M c r := by
  let N := model ha
  let J := inc ha
  let U : N.obj := ⟨u,hu⟩
  haveI : ZF N := modelZF ha
  obtain ⟨A,S,G,D,bad,oa,xa,_,single,_,grid,gd,_,_,_,sd,_⟩ := prod
  obtain ⟨B,sq⟩ := productExists A A
  obtain ⟨T,pair⟩ := conditionsExist U B
  have w : World N C R A U S G B T := ⟨rest.1,eqn,badSub bad,single,grid,sq,pair⟩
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
  obtain ⟨h,seq⟩ := sequenceExists ad.dc hc w od oa xa cl full gd td dd.1 de.1
  obtain ⟨g,map,out⟩ := branchMap seq full w hc td de inside
  have sep {x y} (hx : M.mem x c) (hy : M.mem y c) (often : Often M x y) :
      ¬ M.atPair r (M.app g x) (M.app g y) := by
    have m := splitMeets seq full w gd dd often
    have read := readBranch seq full hc inside (map.2 _ hx).1 (map.2 _ hy).1
      (out x hx) (out y hy) (o:=false) (by intro l;contradiction) w.cantor w.gridLive
      (fun _ => decideGrid w.cantor w.inside w.single w.grid) m
    exact gridInequivalence ad hc eqv code ha hu rest cl eqn od bad single grid m (traceFollow ..)
      (map.2 _ hx).1 (map.2 _ hy).1 read
  refine ⟨g,map,?_⟩
  intro x y hx hy
  have fx := (map.2 _ hx).1
  have fy := (map.2 _ hy).1
  constructor
  · intro rel
    obtain ⟨i,hi,tail⟩ := tailOf ((hc _).mp hx) ((hc _).mp hy) rel
    have m := tailMeets seq full w td de hi tail
    have read := readBranch seq full hc inside fx fy (out x hx) (out y hy)
      (o:=true) (fun _ => tail) w.cantor w.pairLive
      (fun _ => pairDecides w.cantor w.pair w.pairs) m
    obtain ⟨P,hp,b,_,good⟩ := atStage seq full w x y true hi
    have cert : Certifies N R P True := fun _ _ z => iff_true_intro (good rfl _ _ z)
    have vis : Follow J true h x y i P := ⟨i,hi,subRefl _,b⟩
    exact (correlatedTruth code hc ha hu (leftOD ..) rest w.pairs pair hp cert m (traceFollow ..)
      vis fx fy read).mpr trivial
  intro rel
  apply Classical.byContradiction
  intro no
  rcases oftenOf ((hc _).mp hx) ((hc _).mp hy) no with left|right
  · exact sep hx hy left rel
  exact sep hy hx right (eqv.2.2.1 _ _ fx fy rel)

end IU611.Fusion
