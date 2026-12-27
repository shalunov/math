import IU611TriangleSides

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

theorem Frame3.liftPair (k : Frame3 M c r u a s p b t g) (tri : Trio M r t s h)
    (hw : M.mem w h) (dense : Dense M t m) :
    ∃ w' v, M.mem w' h ∧ M.sub w' w ∧ M.mem v m ∧ PairLe M w' v := by
  obtain ⟨i,j,hi,hj,⟨x,y,v,xy,vj,xv⟩,prod⟩ := (tri _).mp hw
  have sj := within k.inside k.cond hj
  have xc := (k.pairs.orient (xy.sub ((k.corr _).mp hi).1)).2.2.1
  obtain ⟨b',sat,inv,ob,n⟩ := saturate k.hc k.eqv k.od sj ((k.cond _).mp hj).2.2 vj
  obtain ⟨i',hi',i'i,_,cut⟩ := sideSlice k.corr hi ob xy ((inv.2.2 _ _ xc (sj _ vj) xv).mpr n)
  obtain ⟨l,lm,li⟩ := dense.2 _ hi'
  have hl := dense.1 _ lm
  obtain ⟨_,e,_⟩ := z.foundation _ ((k.corr _).mp hl).2.1
  obtain ⟨u,w',_,_,rfl⟩ := k.pairs.pairs _ (((k.corr _).mp hl).1 _ e)
  obtain ⟨uC,_,j',eq⟩ := (sat u).mp (cut u w' (li _ e))
  have contact : Contact M false r l j :=
    ⟨u,w',_,e,j',k.eqv.2.2.1 _ _ (sj _ j') uC eq⟩
  obtain ⟨_,t'⟩ := productExists l j
  exact ⟨_,_,(tri _).mpr ⟨_,_,hl,hj,contact,t'⟩,
    productSub t' prod (fun _ k => i'i _ (li _ k)) (fun _ k => k),lm,
    fun _ _ e => ((productPair t').mp e).1⟩

theorem Frame3.projectPair (k : Frame3 M c r u a s p b t g) (tri : Trio M r t s h) :
    Projection M h t (PairLe M) := by
  refine ⟨by apply L.D.binary;unfold PairLe;repeat' foStep,?_,?_,?_,fun _ _ => k.liftPair tri⟩
  · exact fun _ _ _ _ _ _ s r _ _ m => s _ (r _ _ m)
  · exact fun _ _ _ _ _ _ s r _ _ m => r _ _ (s _ m)
  intro w hw
  obtain ⟨_,_,hi,_,⟨_,_,_,_,j,_⟩,p⟩ := (tri _).mp hw
  exact ⟨_,hi,fun _ _ e => ((productPair p).mp e).1,
    fun _ _ l _ m => l _ _ ((productPair p).mpr ⟨m,j⟩)⟩

theorem trioExists (k : Frame3 M c r u a s p b t g) (prod : Product M b c v) :
    ∃ h, Trio M r t s h ∧ M.sub h (M.power v) := by
  let P := fun w => ∃ i j, M.mem i t ∧ M.mem j s ∧ Contact M false r i j ∧ Product M i j w
  obtain ⟨h,e⟩ := separate (M.power v) (P:=P)
    (by unfold P Contact Product;repeat' first | apply flipD | foStep)
  refine ⟨h,fun _ => (e _).trans (and_iff_right_of_imp ?_),fun _ m => ((e _).mp m).1⟩
  rintro ⟨_,_,hi,hj,_,v⟩
  exact (z.power_spec ..).mpr (productSub v prod ((k.corr _).mp hi).1 (within k.inside k.cond hj))

theorem firstTrio (k : Frame3 M c r u a s p b t g) (tri : Trio M r t s h)
    (ob : OD M u u b) (hq : M.mem q s) (l : Link M r p q) (prod : Product M p q v) :
    ∃ w, M.mem w h ∧ PairLe M w b ∧ M.mem b t ∧ ∀ o, SideLe M o w v := by
  obtain ⟨x,z',xp,zq,rxy⟩ := l
  obtain ⟨y,m⟩ := k.pairs.point _ xp
  have hb := (k.corr _).mpr ⟨fun _ e => e,fun e => z.empty_spec _ (e ▸ m),ob⟩
  obtain ⟨w,t'⟩ := productExists b q
  refine ⟨_,(tri _).mpr ⟨_,_,hb,hq,⟨x,y,_,m,zq,rxy⟩,t'⟩,
    fun _ _ e => ((productPair t').mp e).1,hb,?_⟩
  intro o a b c e
  obtain ⟨u,v⟩ := (productPair t').mp e
  exact (productPair prod).mpr ⟨(k.pairs.orient (orientIff.mp u)).1,v⟩

end IU611.Fusion
