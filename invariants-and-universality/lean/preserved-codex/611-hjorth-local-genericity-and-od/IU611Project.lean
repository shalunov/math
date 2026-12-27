import IU611LocalGeneric

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open IU16410
noncomputable section
namespace IU611.Hjorth
universe u
open IU611.L IU611.Martin
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}


variable {u : M.obj}

theorem pullLink (hc : Cantor M c) (e : EquivalenceOn M c r) (od : OD M u u r)
    (k : BadSet M c r u a) (h : Conditions M u a s)
    (hp : M.mem p s) (hq : M.mem q s) (link : Link M r p q) (l : Dense M s d) :
    ∃ v, M.sub v p ∧ M.mem v d ∧ Link M r v q := by
  obtain ⟨x,y,hx,hy,b⟩ := link
  have xc := conditionReal k h hp _ hx
  have yc := conditionReal k h hq _ hy
  obtain ⟨t,m,j,o,g⟩ := saturate hc e od (conditionReal k h hq) ((h _).mp hq).2.2 hy
  have xt := (j.2.2 _ _ xc yc b).mpr g
  obtain ⟨w,zq⟩ := separate p (P:=fun x => M.mem x t) (by repeat' foStep)
  have xw := (zq _).mpr ⟨hx,xt⟩
  have sub : M.sub w p := fun _ w => ((zq _).mp w).1
  have ow : OD M u u w := by
    apply odFromTwo ((h _).mp hp).2.2 o
      (P:=fun p t w => ∀ x, M.mem x w ↔ M.mem x p ∧ M.mem x t)
    · intro α E P T W vp vt vw;repeat' pureStep
    exact fun v => ⟨fun s => z.ext _ _ (fun i => (s i).trans (zq i).symm),fun i => i.symm ▸ zq⟩
  have hw := (h _).mpr ⟨fun _ w => ((h _).mp hp).1 _ (sub _ w),
    fun eq => z.empty_spec _ (eq ▸ xw),ow⟩
  obtain ⟨v,hv,vw⟩ := l.2 _ hw
  obtain ⟨i,hi,_⟩ := z.foundation _ ((h _).mp (l.1 _ hv)).2.1
  obtain ⟨ic,y,yq,t⟩ := (m _).mp ((zq _).mp (vw _ hi)).2
  exact ⟨v,fun _ m => sub _ (vw _ m),hv,i,y,hi,yq,e.2.2.1 _ _
    (conditionReal k h hq _ yq) ic t⟩

theorem reverseLink (e : EquivalenceOn M c r)
    (k : BadSet M c r u a) (h : Conditions M u a s) (hp : M.mem p s) (hq : M.mem q s)
    (l : Link M r p q) : Link M r q p := by
  obtain ⟨_,_,x,y,t⟩ := l
  exact ⟨_,_,y,x,e.2.2.1 _ _ (conditionReal k h hp _ x) (conditionReal k h hq _ y) t⟩

def Hits (M : Sets.{u}) (d b w : M.obj) :=
  ∃ p q, M.mem p d ∧ M.mem q b ∧ Product M p q w

theorem denseBoth (hc : Cantor M c) (e : EquivalenceOn M c r)
    (od : OD M u u r) (k : BadSet M c r u a) (h : Conditions M u a s)
    (l : Grid M r s g) (dd : Dense M s d) (db : Dense M s b) :
    ∃ m, Dense M g m ∧ ∀ w, M.mem w m → Hits M d b w := by
  obtain ⟨m,hm⟩ := separate g (P:=Hits M d b) (by unfold Hits Product;repeat' foStep)
  refine ⟨_,⟨fun _ i => ((hm _).mp i).1,?_⟩,fun _ i => ((hm _).mp i).2⟩
  intro w hw
  obtain ⟨p,q,hp,hq,v,t⟩ := (l _).mp hw
  obtain ⟨i,ip,id',iq⟩ := pullLink hc e od k h hp hq v dd
  have is' := dd.1 _ id'
  obtain ⟨j,jq,jb,ji⟩ := pullLink hc e od k h hq is' (reverseLink e k h is' hq iq) db
  have js := db.1 _ jb
  obtain ⟨_,prod⟩ := productExists i j
  have g' := (l _).mpr ⟨_,_,is',js,reverseLink e k h js is' ji,prod⟩
  exact ⟨_,(hm _).mpr ⟨g',_,_,id',jb,prod⟩,productSub prod t ip jq⟩

variable {C R U A S G T D V : N.obj}

def Coordinates (J : Inclusion N M) (S : N.obj) (f : M.obj) :=
  ∀ D V, Dense N S D → Dense N S V →
    ∃ i, M.mem i M.omega ∧ Hits M (J.up D) (J.up V) (M.app f i)

theorem coordinates (J : Inclusion N M) (hc : Cantor N C) (e : EquivalenceOn N C R)
    (od : OD N U U R) (k : BadSet N C R U A) (h : Conditions N U A S)
    (l : Grid N R S G) (d : AllDense N G T) (ch : GenericChain M (J.up G) (J.up T) p f) :
    Coordinates J S f := by
  intro D V dd db
  obtain ⟨_,m,u⟩ := denseBoth hc e od k h l dd db
  obtain ⟨i,w,hi,a,b⟩ := meetLocal J d ch m
  obtain ⟨_,_,x,y,t⟩ := u _ b
  refine ⟨i,hi,_,_,J.mem.mpr x,J.mem.mpr y,?_⟩
  rw [←(val (graph ch.1) a).2]
  exact productUp J t

end IU611.Hjorth
