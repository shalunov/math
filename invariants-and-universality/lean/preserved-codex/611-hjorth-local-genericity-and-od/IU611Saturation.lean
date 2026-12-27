import IU611Omission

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

theorem cantorOD (u : M.obj) (hc : Cantor M c) : OD M u u c := by
  apply odFrom (leftOD u u) (P:=fun _ c => Cantor M c)
  · intro α E U C _ vc;unfold Cantor;repeat' pureStep
  exact fun t => ⟨fun k => z.ext _ _ (fun i => (k i).trans (hc i).symm),fun l => l.symm ▸ hc⟩

def BadSet (M : Sets.{u}) [ZF M] (c r u a : M.obj) :=
  ∀ x, M.mem x a ↔ ∃ y, Twin M c r u x y

theorem badSetExists (hc : Cantor M c) (od : OD M u u r) :
    ∃ a, BadSet M c r u a ∧ OD M u u a := by
  obtain ⟨a,h⟩ := separate c (P:=fun x => ∃ y, Twin M c r u x y)
    (by unfold Twin Invariant;repeat' first | apply D.relativeOD | foStep)
  have k : BadSet M c r u a :=
    fun x => (h _).trans (and_iff_right_of_imp fun ⟨_,e⟩ => e.1)
  refine ⟨a,k,?_⟩
  apply odFromThree (cantorOD u hc) od (leftOD u u) (P:=BadSet M)
  · intro α E C R U A vc vr vu va
    unfold BadSet Twin Invariant
    repeat' first | apply odD | pureStep
  exact fun t => ⟨fun l => z.ext _ _ (fun i => (l i).trans (k i).symm),fun l => l.symm ▸ k⟩

def Saturation (M : Sets.{u}) (c r p a : M.obj) :=
  ∀ y, M.mem y a ↔ M.mem y c ∧ ∃ x, M.mem x p ∧ M.atPair r x y

theorem saturate (hc : Cantor M c) (e : EquivalenceOn M c r) (od : OD M u u r)
    (hp : M.sub p c) (op : OD M u u p) (hx : M.mem x p) :
    ∃ a, Saturation M c r p a ∧ Invariant M c r a ∧ OD M u u a ∧ M.mem x a := by
  obtain ⟨a,h⟩ := separate c (P:=fun y => ∃ x, M.mem x p ∧ M.atPair r x y) (by repeat' foStep)
  have m := hp _ hx
  have l := (h _).mpr ⟨m,_,hx,e.2.1 _ m⟩
  refine ⟨a,h,⟨fun _ b => ((h _).mp b).1,fun i => z.empty_spec _ (i ▸ l),?_⟩,?_,l⟩
  · intro v w hv hw t
    rw [h,h]
    constructor
    · rintro ⟨_,i,hi,g⟩
      exact ⟨hw,i,hi,e.2.2.2 _ _ _ (hp _ hi) hv hw g t⟩
    rintro ⟨_,i,hi,g⟩
    exact ⟨hv,i,hi,e.2.2.2 _ _ _ (hp _ hi) hw hv g (e.2.2.1 _ _ hv hw t)⟩
  apply odFromThree (cantorOD u hc) od op (P:=Saturation M)
  · intro α E C R P A vc vr vp va;unfold Saturation;repeat' pureStep
  exact fun t => ⟨fun k => z.ext _ _ (fun i => (k i).trans (h i).symm),fun l => l.symm ▸ h⟩

theorem twinInCondition (hc : Cantor M c) (e : EquivalenceOn M c r)
    (od : OD M u u r) (k : BadSet M c r u a) (h : Conditions M u a s)
    (hp : M.mem p s) (hx : M.mem x p) :
    ∃ y, M.mem y p ∧ Twin M c r u x y := by
  obtain ⟨sub,_,op⟩ := (h _).mp hp
  obtain ⟨w,t⟩ := (k _).mp (sub _ hx)
  have pc : M.sub p c := by
    intro v hv
    obtain ⟨_,l⟩ := (k _).mp (sub _ hv)
    exact l.1
  obtain ⟨_,l,m,n,v⟩ := saturate hc e od pc op hx
  obtain ⟨y,hy,g⟩ := ((l _).mp ((t.2.2.2 _ m n).mp v)).2
  refine ⟨y,hy,t.1,pc _ hy,fun f => t.2.2.1 (e.2.2.2 _ _ _ t.1 (pc _ hy) t.2.1 f g),?_⟩
  exact fun _ j o => (t.2.2.2 _ j o).trans (j.2.2 _ _ (pc _ hy) t.2.1 g).symm

def Link (M : Sets.{u}) (r p q : M.obj) :=
  ∃ x y, M.mem x p ∧ M.mem y q ∧ M.atPair r x y

theorem compatibleSplit (hc : Cantor M c) (e : EquivalenceOn M c r)
    (od : OD M u u r) (k : BadSet M c r u a) (h : Conditions M u a s)
    (hp : M.mem p s) (hq : M.mem q s) (l : Link M r p q) :
    ∃ x y w, M.mem x p ∧ M.mem y q ∧ M.mem w p ∧ M.atPair r x y ∧
      Twin M c r u x w ∧ ¬ M.atPair r w y := by
  obtain ⟨x,y,hx,hy,t⟩ := l
  obtain ⟨w,hw,m⟩ := twinInCondition hc e od k h hp hx
  obtain ⟨_,n⟩ := (k _).mp (((h _).mp hq).1 _ hy)
  exact ⟨_,_,_,hx,hy,hw,t,m,fun g =>
    m.2.2.1 (e.2.2.2 _ _ _ m.1 n.1 m.2.1 t (e.2.2.1 _ _ m.2.1 n.1 g))⟩

end IU611.Hjorth
