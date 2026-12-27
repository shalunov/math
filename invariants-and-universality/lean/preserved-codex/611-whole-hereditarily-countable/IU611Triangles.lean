import IU611Broad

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

structure Frame3 (M : Sets.{u}) [ZF M] (c r u a s p b t g : M.obj) : Prop where
  hc : Cantor M c
  eqv : EquivalenceOn M c r
  od : OD M u u r
  inside : M.sub a c
  cond : Conditions M u a s
  start : M.mem p s
  pairs : Panel M c r u p b
  corr : Conditions M u b t
  grid : Grid M r s g

def Contact (M : Sets.{u}) (o : Bool) (r i j : M.obj) :=
  ∃ x y z, Flip M o i x y ∧ M.mem z j ∧ M.atPair r x z

def Trio (M : Sets.{u}) (r t s h : M.obj) :=
  ∀ w, M.mem w h ↔ ∃ i j, M.mem i t ∧ M.mem j s ∧ Contact M false r i j ∧ Product M i j w

variable {o : Bool} {a' b' v' : M.obj}

theorem Frame3.changeSide (k : Frame3 M c r u a s p b t g)
    (hi : M.mem i t) (hj : M.mem j s) (m : Contact M o r i j) : Contact M (!o) r i j := by
  obtain ⟨x,y,z',l,m,h⟩ := m
  have tw := (k.pairs.orient (l.sub ((k.corr _).mp hi).1)).2.2
  have sub := within k.inside k.cond hj
  obtain ⟨_,w,v,od,q⟩ := saturate k.hc k.eqv k.od sub ((k.cond _).mp hj).2.2 m
  have e := (tw.2.2 _ v od).mp ((v.2.2 _ _ tw.1 (sub _ m) h).mpr q)
  obtain ⟨_,r,u⟩ := ((w _).mp e).2
  exact ⟨_,_,_,l.rev,r,k.eqv.2.2.1 _ _ (sub _ r) tw.2.1 u⟩

theorem Frame3.contact (k : Frame3 M c r u a s p b t g)
    (hi : M.mem i t) (hj : M.mem j s) (o o' : Bool)
    (m : Contact M o r i j) : Contact M o' r i j := by
  cases o <;> cases o' <;> first | exact m | exact k.changeSide hi hj m

theorem Frame3.face (k : Frame3 M c r u a s p b t g) (tri : Trio M r t s h)
    (hw : M.mem w h) (o : Bool) :
    ∃ i j d, M.mem i t ∧ M.mem j s ∧ Product M i j w ∧ Contact M o r i j ∧
      Side M o i d ∧ M.mem d s ∧ Link M r d j := by
  obtain ⟨i,j,hi,hj,e,l⟩ := (tri _).mp hw
  obtain ⟨d,m,w⟩ := sideExists o k.pairs k.corr hi k.cond k.start
  have f := k.contact hi hj false o e
  refine ⟨i,j,d,hi,hj,l,f,m,w,?_⟩
  obtain ⟨_,_,_,b,u,v⟩ := f
  exact ⟨_,_,(m _).mpr ⟨_,b⟩,u,v⟩

theorem sideSlice (co : Conditions M u b t) (hi : M.mem i t)
    (od : OD M u u d) (l : Flip M o i x y) (hx : M.mem x d) :
    ∃ j, M.mem j t ∧ M.sub j i ∧ Flip M o j x y ∧ ∀ z w, Flip M o j z w → M.mem z d := by
  let R := fun a b => (if o then M.mem b d else M.mem a d)
  let T := fun z => ∃ a b, z = M.ordered a b ∧ R a b
  obtain ⟨j,e⟩ := separate i (P:=T)
    (by cases o <;> simp [T,R] <;> repeat' foStep)
  have sub : M.sub j i := fun _ h => ((e _).mp h).1
  have iff (x y) : Flip M o j x y ↔ Flip M o i x y ∧ M.mem x d := by
    cases o
    · change M.mem (M.ordered x y) j ↔ _
      rw [e]
      refine and_congr Iff.rfl ⟨?_,fun m => ⟨x,y,rfl,m⟩⟩
      rintro ⟨_,_,eq,m⟩
      obtain ⟨rfl,rfl⟩ := orderedEq.mp eq
      exact m
    change M.mem (M.ordered y x) j ↔ _
    rw [e]
    refine and_congr Iff.rfl ⟨?_,fun m => ⟨y,x,rfl,m⟩⟩
    rintro ⟨_,_,eq,m⟩
    obtain ⟨rfl,rfl⟩ := orderedEq.mp eq
    exact m
  have m := (iff _ _).mpr ⟨l,hx⟩
  have ne : j ≠ M.empty := by
    intro e
    rw [e] at m
    cases o
    · exact z.empty_spec (M.ordered x y) m
    exact z.empty_spec (M.ordered y x) m
  obtain ⟨ib,_,oi⟩ := (co _).mp hi
  refine ⟨_,(co _).mpr ⟨fun _ h => ib _ (sub _ h),ne,?_⟩,sub,m,fun _ _ h => ((iff _ _).mp h).2⟩
  apply odFromTwo oi od (P:=fun i d j => ∀ z, M.mem z j ↔ M.mem z i ∧
    ∃ a b, z = M.ordered a b ∧ (if o then M.mem b d else M.mem a d))
  · intro α E I D J hi hd hj;cases o <;> simp <;> repeat' pureStep
  exact fun _ => ⟨fun h => z.ext _ _ (fun i => (h i).trans (e i).symm),fun eq => eq.symm ▸ e⟩

theorem productPair (v : Product M i j w) :
    M.atPair w x y ↔ M.mem x i ∧ M.mem y j := by
  refine ⟨?_,fun l => (v _).mpr ⟨_,_,l.1,l.2,rfl⟩⟩
  intro h
  obtain ⟨_,_,a,b,e⟩ := (v _).mp h
  obtain ⟨rfl,rfl⟩ := orderedEq.mp e
  exact ⟨a,b⟩

end IU611.Fusion
