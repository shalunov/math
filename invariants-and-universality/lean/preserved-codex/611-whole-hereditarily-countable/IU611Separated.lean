import IU611TriangleRead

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

theorem attackTriple (dc : DCR M) (hc : Cantor M c) (cl : LocalClosure J C)
    (k : Frame3 N C R U A S P B' T G) (ob : OD N U U B') (hq : N.mem Q S)
    (link : Link N R P Q) (prod : Product N P Q V) :
    ∃ H a' x y z, Meets N H a' ∧ Traceable J H a' ∧ Trio N R T S H ∧
      N.mem B' T ∧ Image N H (PairLe N) a' B' ∧
      (∀ o, Image N H (SideLe N o) a' V) ∧
      M.mem x c ∧ M.mem y c ∧ M.mem z c ∧
      Records J G (Image N H (SideLe N false) a') x z ∧
      Records J G (Image N H (SideLe N true) a') y z ∧
      Records J T (Image N H (PairLe N) a') x y := by
  obtain ⟨H,t,h,s⟩ := smallTrio k cl
  obtain ⟨W,w,b,hb,both⟩ := firstTrio k t ob hq link prod
  obtain ⟨a',m,u,l⟩ := actualFilter dc hc h s w
  have recs (o : Bool) := filterRecords J hc k.hc (gridLive k)
    ((k.projectSide t o).meets m) ((k.projectSide t o).traced u)
    (fun _ => decideGrid k.hc k.inside k.cond k.grid)
  obtain ⟨x,z',hx,hz,left⟩ := recs false
  obtain ⟨y,r,hy,hr,right⟩ := recs true
  obtain ⟨rfl,corr⟩ := readFromTwo k t m hc hz hr left right
  exact ⟨H,a',x,y,z',m,u,t,hb,⟨_,w,l,b⟩,fun o => ⟨_,w,l,both o⟩,hx,hy,hz,left,right,corr⟩

theorem noPositiveName (ad : ADPlus M) (hc : Cantor M c) (e : EquivalenceOn M c r)
    (code : ReadsGraph M c r u d t l f n)
    (ha : M.isTrans a) (hu : Inner M a u) {C R A S G V : (model ha).obj}
    (rest : Restricts (inc ha) c r C R) (cl : LocalClosure (inc ha) C)
    (eqv : EquivalenceOn (model ha) C R)
    (od : @OD (model ha) (modelZF ha) ⟨u,hu⟩ ⟨u,hu⟩ R)
    (bad : @BadSet (model ha) (modelZF ha) C R ⟨u,hu⟩ A)
    (cond : @Conditions (model ha) (modelZF ha) ⟨u,hu⟩ A S)
    (grid : Grid (model ha) R S G)
    (name : ∀ A', Meets (model ha) G A' → Traceable (inc ha) G A' →
      ∀ x y, M.mem x c → M.mem y c → Records (inc ha) G A' x y →
        (Hit (model ha) G A' ((model ha).atPair V (model ha).empty) ↔ M.atPair r x y))
    (W : (model ha).obj) (hw : (model ha).mem W G) :
    ¬ (model ha).atPair V (model ha).empty W := by
  let N := model ha
  haveI : ZF N := modelZF ha
  intro pos
  obtain ⟨P,Q,hp,hq,link,prod⟩ := (grid _).mp hw
  obtain ⟨B,partners,ob⟩ := partnersExist rest.1 ((cond _).mp hp).2.2 od
  obtain ⟨T,corr⟩ := conditionsExist (M:=N) ⟨u,hu⟩ B
  have k : Frame3 N C R ⟨u,hu⟩ A S P B T G :=
    ⟨rest.1,eqv,od,badSub bad,cond,hp,partnerPanel rest.1 eqv od bad cond hp partners,corr,grid⟩
  obtain ⟨H,a',x,y,v,m,h,tr,hb,hit,sides,hx,hy,hv,lx,ly,xy⟩ :=
    attackTriple ad.dc hc cl k ob hq link prod
  have l := k.projectSide tr false
  have q := k.projectSide tr true
  have rv := (name _ (l.meets m) (l.traced h) _ _ hx hv lx).mp ⟨W,hw,sides false,pos⟩
  have sv := (name _ (q.meets m) (q.traced h) _ _ hy hv ly).mp ⟨W,hw,sides true,pos⟩
  have neg : Certifies N R B False :=
    fun _ _ e => iff_false_intro (partners.edge e).2.2.2.2.1
  have p := k.projectPair tr
  exact (correlatedTruth code hc ha hu (leftOD ..) rest partners.pairs corr hb neg
    (p.meets m) (p.traced h) hit hx hy xy).mp
    (e.2.2.2 _ _ _ hx hv hy rv (e.2.2.1 _ _ hy hv sv))

theorem gridInequivalence (ad : ADPlus M) (hc : Cantor M c) (e : EquivalenceOn M c r)
    (code : ReadsGraph M c r u d t l f n)
    (ha : M.isTrans a) (hu : Inner M a u) {C R A S G : (model ha).obj}
    (rest : Restricts (inc ha) c r C R) (cl : LocalClosure (inc ha) C)
    (eqv : EquivalenceOn (model ha) C R)
    (od : @OD (model ha) (modelZF ha) ⟨u,hu⟩ ⟨u,hu⟩ R)
    (bad : @BadSet (model ha) (modelZF ha) C R ⟨u,hu⟩ A)
    (cond : @Conditions (model ha) (modelZF ha) ⟨u,hu⟩ A S)
    (grid : Grid (model ha) R S G)
    {a' : (model ha).obj → Prop} (m : Meets (model ha) G a') (tr : Traceable (inc ha) G a')
    (hx : M.mem x c) (hy : M.mem y c) (read : Records (inc ha) G a' x y) : ¬ M.atPair r x y := by
  obtain ⟨_,name⟩ := packetName code hc ha hu rest G
  intro eq
  obtain ⟨W,hw,_,v⟩ := (name _ m tr _ _ hx hy read).mpr eq
  exact noPositiveName ad hc e code ha hu rest cl eqv od bad cond grid name W hw v

end IU611.Fusion
