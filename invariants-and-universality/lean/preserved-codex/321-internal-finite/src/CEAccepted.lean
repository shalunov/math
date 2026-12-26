import CEQuotient
open IU16410 IU823FO Classical
noncomputable section
namespace CE321
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

variable {X Y Z : Form M} {r s t : M.obj}
structure Triangle (M : Model.{u}) (r s t : M.obj) : Prop where
  ab : ∀ x y, M.atPair r x y → ∃ z, M.atPair s y z ∧ M.atPair t x z
  bc : ∀ y z, M.atPair s y z → ∃ x, M.atPair r x y ∧ M.atPair t x z
  ac : ∀ x z, M.atPair t x z → ∃ y, M.atPair r x y ∧ M.atPair s y z

theorem Link.triangle (p : Link X Y r) (q : Link Y Z s) :
    Triangle M r s (mul M X.car Z.car r s) := by
  refine ⟨?_,?_,fun _ _ => (p.mulAt q).mp⟩
  · intro x y e
    obtain ⟨z,h⟩ := q.left _ (p.at e).2
    exact ⟨z,h,(p.mulAt q).mpr ⟨y,e,h⟩⟩
  · intro y z e
    obtain ⟨x,h⟩ := p.right _ (q.at e).1
    exact ⟨x,h,(p.mulAt q).mpr ⟨y,h,e⟩⟩

def greatestCode (M : Model.{u}) (a : M.obj) (p : M.obj → Prop) :=
  M.sUnion (cut M (M.power (prod M a a)) fun r => p r ∧ Refl M a r)
variable {I : Type u} {F : I → Form M} {E : I → I → M.obj → Prop} {i j k : I}
structure Laws (F : I → Form M) (E : I → I → M.obj → Prop) : Prop where
  internal : ∀ i j, D (base M) (E i j)
  valid : ∀ {i j r}, E i j r → Link (F i) (F j) r
  ident : ∀ i, E i i (diag M (F i).car)
  rev : ∀ {i j r}, E i j r → E j i (flip M (F i).car (F j).car r)
  triangle : ∀ {i j k r s t}, E i j r → E j k s →
    Link (F i) (F k) t → Triangle M r s t → E i k t

def theta (F : I → Form M) (E : I → I → M.obj → Prop) (i : I) :=
  greatestCode M (F i).car (E i i)
def Permitted (F : I → Form M) (E : I → I → M.obj → Prop) (i j : I) (r : M.obj) :=
  E i j r ∧ Saturated M (theta F E i) (theta F E j) r

variable (L : Laws F E)
include L
theorem Laws.comp (p : E i j r) (q : E j k s) :
    E i k (mul M (F i).car (F k).car r s) :=
  L.triangle p q ((L.valid p).comp (L.valid q)) ((L.valid p).triangle (L.valid q))
theorem Laws.greatest (i : I) :
    Kernel (F i) (theta F E i) ∧ E i i (theta F E i) ∧
    (∀ r, E i i r → Refl M (F i).car r → M.sub r (theta F E i)) ∧
    mul M (F i).car (F i).car (theta F E i) (theta F E i) = theta F E i := by
  obtain ⟨r,p,h,k,t⟩ := kernel_exists (F i) (E i i) (L.internal i i)
    (fun _ => L.valid) (L.ident i) (fun _ => L.rev) (fun _ _ => L.comp)
  have d : D (base M) (fun s => E i i s ∧ Refl M (F i).car s) := by
    apply D.and (L.internal _ _); unfold Refl; ob
  have e : theta F E i = r := by
    unfold theta greatestCode
    apply M.ext; intro z; rw [M.union_spec]
    constructor
    · rintro ⟨s,hs,hz⟩
      obtain ⟨_,u,v⟩ := (mem_cut _ d _).mp hs
      exact k _ u v z hz
    · intro hz
      exact ⟨r,(mem_cut _ d _).mpr ⟨(M.power_spec _ _).mpr p.typed,h,p.refl⟩,hz⟩
  rw [e]; exact ⟨p,h,k,t⟩
theorem Laws.ker (i : I) : Kernel (F i) (theta F E i) := (L.greatest i).1
theorem Laws.acc (i : I) : E i i (theta F E i) := (L.greatest i).2.1

theorem Laws.collapse (p : E i j r) (u : M.atPair r x z) (v : M.atPair r y z) :
    M.atPair (theta F E i) x y := by
  have q := L.valid p
  have h := L.comp p (L.rev p)
  have m := (L.greatest i).2.2.1 _ h (fun a ha => by
    obtain ⟨b,hb⟩ := q.left a ha
    exact (q.mulAt q.rev).mpr ⟨b,hb,q.flipAt.mpr hb⟩)
  exact m _ ((q.mulAt q.rev).mpr ⟨z,u,q.flipAt.mpr v⟩)

theorem Laws.sound (p : E i j r) :
    Sound M (theta F E i) (theta F E j) r := by
  have q := L.valid p
  intro x y a b e h
  constructor
  · intro u
    have k := L.comp (L.rev p) (L.acc i)
    have w {x z : M.obj} := q.rev.mulAt (L.ker i).toLink (x:=x) (z:=z)
    exact L.collapse k (w.mpr ⟨x,q.flipAt.mpr e,u⟩)
      (w.mpr ⟨a,q.flipAt.mpr h,(L.ker i).refl _ (q.at h).1⟩)
  · intro u
    have k := L.comp p (L.acc j)
    have w {x z : M.obj} := q.mulAt (L.ker j).toLink (x:=x) (z:=z)
    exact L.collapse k (w.mpr ⟨y,e,u⟩)
      (w.mpr ⟨b,h,(L.ker j).refl _ (q.at h).2⟩)

theorem Laws.saturate (p : E i j r) :
    ∃ s, Permitted F E i j s ∧ M.sub r s := by
  have m := L.ker i
  have n := L.ker j
  have q := L.valid p
  have u {x z : M.obj} := m.toLink.mulAt q (x:=x) (z:=z)
  have v {x z : M.obj} := (m.toLink.comp q).mulAt n.toLink (x:=x) (z:=z)
  refine ⟨_,⟨L.comp (L.comp (L.acc i) p) (L.acc j),?_⟩,?_⟩
  · intro x y a b e h k
    obtain ⟨z,l,w⟩ := v.mp e
    obtain ⟨t,g,f⟩ := u.mp l
    exact v.mpr ⟨z,u.mpr ⟨t,m.trans (m.sym h) g,f⟩,n.trans w k⟩
  · exact q.mono fun x y h => v.mpr
      ⟨y,u.mpr ⟨x,m.refl _ (q.at h).1,h⟩,n.refl _ (q.at h).2⟩

theorem Laws.subKernel (p : Link (F i) (F i) r) (h : M.sub r (theta F E i)) : E i i r := by
  have m := L.ker i
  have e := L.acc i
  apply L.triangle e e p
  refine ⟨?_,?_,?_⟩
  · intro a c ac
    obtain ⟨b,ab⟩ := p.left a (m.at ac).1
    exact ⟨b,m.trans (m.sym ac) (h _ ab),ab⟩
  · intro c b cb
    obtain ⟨a,ab⟩ := p.right b (m.at cb).2
    exact ⟨a,m.trans (h _ ab) (m.sym cb),ab⟩
  · intro a b ab
    exact ⟨a,m.refl a (p.at ab).1,h _ ab⟩

theorem Laws.down (p : E i j r) (q : Link (F i) (F j) s) (sub : M.sub s r) : E i j s := by
  have a := L.valid p
  have w := q.comp a.rev
  have b := L.subKernel w (w.mono fun x y e => by
    obtain ⟨z,h,t⟩ := (q.mulAt a.rev).mp e
    exact L.collapse p (sub _ h) (a.flipAt.mp t))
  apply L.triangle b p q
  refine ⟨?_,?_,?_⟩
  · intro x y e
    obtain ⟨z,h,t⟩ := (q.mulAt a.rev).mp e
    exact ⟨z,a.flipAt.mp t,h⟩
  · intro y z e
    obtain ⟨x,h⟩ := q.right z (a.at e).2
    exact ⟨x,(q.mulAt a.rev).mpr ⟨z,h,a.flipAt.mpr e⟩,h⟩
  · intro x z h
    exact ⟨x,(q.mulAt a.rev).mpr ⟨z,h,a.flipAt.mpr (sub _ h)⟩,sub _ h⟩

theorem Laws.identity (i : I) : Permitted F E i i (theta F E i) := by
  have m := L.ker i
  exact ⟨L.acc i,fun _ _ _ _ h e t => m.trans (m.trans (m.sym e) h) t⟩
theorem Laws.inverse (p : Permitted F E i j r) :
    Permitted F E j i (flip M (F i).car (F j).car r) := by
  have e := L.valid p.1
  exact ⟨L.rev p.1,fun _ _ _ _ h u v => e.flipAt.mpr (p.2 _ _ _ _ (e.flipAt.mp h) v u)⟩
theorem Laws.compose (p : Permitted F E i j r) (q : Permitted F E j k s) :
    Permitted F E i k (mul M (F i).car (F k).car r s) := by
  have a := L.valid p.1
  have b := L.valid q.1
  refine ⟨L.comp p.1 q.1,?_⟩
  intro x z u v h l n
  obtain ⟨y,e,t⟩ := (a.mulAt b).mp h
  have d := (L.ker j).refl y (a.at e).2
  exact (a.mulAt b).mpr ⟨y,p.2 _ _ _ _ e l d,q.2 _ _ _ _ t d n⟩
theorem Laws.iso (p : Permitted F E i j r) :
    Iso M (quot M (F i).car (theta F E i)) (quot M (F j).car (theta F E j))
      (qmeet M (F i).car (theta F E i)) (qmeet M (F j).car (theta F E j))
      (induced M (F i).car (F j).car (theta F E i) (theta F E j) r) :=
  (L.valid p.1).iso (L.ker i) (L.ker j) p.2 (L.sound p.1)

end CE321
