import IU611DecidedSquare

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
theorem regionalMap (ad : ADPlus M) (hc : Cantor M c) (er : EquivalenceOn M c r)
    (ek : EquivalenceOn M c k)
    (code : ReadsGraph M c r u d t l f n) (key : ReadsGraph M c k v d' t' l' f' n')
    (ha : M.isTrans a) (hu : Inner M a u) (hv : Inner M a v) {C R K A U X : (model ha).obj}
    (rest : Restricts (inc ha) c r C R) (rk : Restricts (inc ha) c k C K)
    (cl : LocalClosure (inc ha) C)
    (ou : @OD (model ha) (modelZF ha) U U ⟨u,hu⟩)
    (ov' : @OD (model ha) (modelZF ha) U U ⟨v,hv⟩)
    (ok : @OD (model ha) (modelZF ha) U U K)
    (oa : @OD (model ha) (modelZF ha) U U A) (xa : (model ha).mem X A)
    (bad : ∀ x, (model ha).mem x A → (model ha).mem x C ∧ @NoCell (model ha) (modelZF ha) U C K x)
    (same : ∀ x y, (model ha).mem x A → (model ha).mem y A → (model ha).atPair R x y) :
    Reduction M c r ∨ VerticalMap M c r k := by
  let N := model ha
  let J := inc ha
  haveI : ZF N := modelZF ha
  have sub : N.sub A C := fun _ m => (bad _ m).1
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

  have flat : Flat N C U A S V G := ⟨rest.1,sub,single,prod,grid⟩
  obtain ⟨bank,name⟩ := packetName code hc ha hu rest G
  have ma : N.mem A S := (single _).mpr ⟨subRefl _,fun e => ZF.empty_spec (M:=N) _ (e ▸ xa),oa⟩
  obtain ⟨P,I,mp,ip,Z,dec⟩ := decidedSquare ad.dc hc er cl flat (B':=bank) name ma
  obtain ⟨_,mp'⟩ := flat.nonempty mp
  obtain ⟨_,st⟩ := startingStage eqn (flat.inC mp) ((single _).mp mp).2.2 mp'
  obtain ⟨h,ini,seq⟩ := sequenceFrom ad.dc hc w ov (st.enlarge ((single _).mp mp).1)
    cl full gd td dd.1 de.1
  obtain ⟨g,map,out⟩ := branchMap seq full w hc td de inside
  have sep {x y} (hx : M.mem x c) (hy : M.mem y c) (often : Often M x y) :
      (M.atPair r (M.app g x) (M.app g y) ↔ Z) ∧ ¬ M.atPair k (M.app g x) (M.app g y) := by
    have m := splitMeets seq full w gd dd often
    have read := readBranch seq full hc inside (map.2 _ hx).1 (map.2 _ hy).1
      (out x hx) (out y hy) (o:=false) (by intro l;contradiction) w.cantor w.gridLive
      (fun _ => decideGrid w.cantor w.inside w.single w.grid) m

    exact ⟨dec _ m (traceFollow ..) (initialSquare seq ini st ip x y) _ _
      (map.2 _ hx).1 (map.2 _ hy).1 read,
      freeInequivalence ad hc ek key ha hv rk cl prod ov' ok bad single grid m (traceFollow ..)
        (map.2 _ hx).1 (map.2 _ hy).1 read⟩
  have diff {x y} (hx : M.mem x c) (hy : M.mem y c) (no : ¬ E0 M x y) :
      (M.atPair r (M.app g x) (M.app g y) ↔ Z) ∧ ¬ M.atPair k (M.app g x) (M.app g y) := by
    rcases oftenOf ((hc _).mp hx) ((hc _).mp hy) no with left|right
    · exact sep hx hy left
    obtain ⟨e,b⟩ := sep hy hx right
    have fx := (map.2 _ hx).1
    have fy := (map.2 _ hy).1
    exact ⟨⟨fun h => e.mp (er.2.2.1 _ _ fx fy h),fun h => er.2.2.1 _ _ fy fx (e.mpr h)⟩,
      fun h => b (ek.2.2.1 _ _ fx fy h)⟩
  have tailRel {x y} (hx : M.mem x c) (hy : M.mem y c) (rel : E0 M x y) :
      M.atPair r (M.app g x) (M.app g y) := by
    have fx := (map.2 _ hx).1
    have fy := (map.2 _ hy).1
    obtain ⟨i,hi,tail⟩ := tailOf ((hc _).mp hx) ((hc _).mp hy) rel
    have m := tailMeets seq full w td de hi tail
    have read := readBranch seq full hc inside fx fy (out x hx) (out y hy)
      (o:=true) (fun _ => tail) w.cantor w.pairLive
      (fun _ => pairDecides w.cantor w.pair w.pairs) m
    obtain ⟨p,hp,b,_,_⟩ := atStage seq full w x y true hi
    have cert : Certifies N R p True := by
      intro _ _ z
      obtain ⟨l,j⟩ := (productPair sq).mp (((pair _).mp hp).1 _ z)
      exact iff_true_intro (same _ _ l j)
    have vis : Follow J true h x y i p := ⟨i,hi,subRefl _,b⟩
    exact (correlatedTruth code hc ha hu ou rest w.pairs pair hp cert m (traceFollow ..)
      vis fx fy read).mpr trivial
  by_cases hZ : Z
  · refine .inr ⟨g,map,?_,?_⟩
    · intro x y hx hy
      by_cases e : E0 M x y
      · exact tailRel hx hy e
      exact (diff hx hy e).1.mpr hZ
    exact fun _ _ hx hy eq => Classical.byContradiction fun no => (diff hx hy no).2 eq
  exact .inl ⟨g,map,fun _ _ hx hy => ⟨tailRel hx hy,fun h =>
    Classical.byContradiction fun no => hZ ((diff hx hy no).1.mp h)⟩⟩

end IU611.Fusion
