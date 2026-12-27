import IU611Blocked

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

theorem smallFamily (ad : AD M) (h : M.AtMost b M.omega)
    (subs : ∀ x, M.mem x a → M.sub x b) (od : ∀ x, M.mem x a → OD M u v x) :
    M.AtMost a M.omega := by
  obtain ⟨g,m,k⟩ := h
  let R := fun x i => ∃ t, M.mem t x ∧ M.atPair g t i
  have reflects (x) (hx : M.mem x a) (i) (hi : M.mem i b) : R x (M.app g i) ↔ M.mem i x := by
    refine ⟨?_,fun l => ⟨_,l,(m.2 _ hi).2⟩⟩
    rintro ⟨t,e,w⟩
    exact (k _ _ hi (subs _ hx _ e) (val (graph m) w).2).symm ▸ e
  refine odCountable ad (R:=R) (by apply D.binary;unfold R;repeat' foStep) ?_ od
  intro x y hx hy eq
  apply z.ext
  intro i
  by_cases hi : M.mem i b
  · exact (reflects x hx i hi).symm.trans ((eq _ (m.2 _ hi).1).trans (reflects y hy i hi))
  exact ⟨fun l => False.elim (hi (subs _ hx _ l)),fun l => False.elim (hi (subs _ hy _ l))⟩

theorem smallBits (ad : AD M) (bits : ∀ x, M.mem x a → M.Map x M.omega M.two)
    (od : ∀ x, M.mem x a → OD M u v x) : M.AtMost a M.omega := by
  refine odCountable ad (R:=fun x i => M.atPair x i M.empty) (by apply D.binary;repeat' foStep) ?_ od
  intro x y hx hy e
  have m := bits _ hx
  have k := bits _ hy
  apply graphExt (graph m) (graph k)
  intro i hi
  apply bitsEq (m.2 _ hi).1 (k.2 _ hi).1
  have at0 (f) (h : M.Map f M.omega M.two) : M.atPair f i M.empty ↔ M.app f i = M.empty :=
    ⟨fun a => (val (graph h) a).2.symm,fun p => p ▸ (h.2 _ hi).2⟩
  exact (at0 _ m).symm.trans ((e _ hi).trans (at0 _ k))

def SmallUp {N M : Sets.{u}} (J : Inclusion N M) (A : N.obj) :=
  M.AtMost (J.up A) M.omega

omit zn in
theorem SmallUp.sub (J : Inclusion N M) {A B : N.obj} (h : SmallUp J B) (l : N.sub A B) :
    SmallUp J A := by
  apply atMostTrans (subsetInj _) h
  intro x hx
  obtain ⟨_,e,rfl⟩ := (J.members _ _).mp hx
  exact J.mem.mpr (l _ e)

theorem SmallUp.square (J : Inclusion N M) {A B : N.obj} (h : SmallUp J A)
    (l : Product N A A B) : SmallUp J B := by
  apply countableSquare h
  intro x hx
  obtain ⟨_,e,rfl⟩ := (J.members _ _).mp hx
  obtain ⟨i,j,hi,hj,rfl⟩ := (l _).mp e
  exact ⟨_,_,J.mem.mpr hi,J.mem.mpr hj,J.ordered⟩

variable {a' : Tape M}

theorem membersOD (hu : Ordinals M u) (s : Seed M u (IU823FO.degree a') t)
    (A : (model s.2.1).obj) :
    ∀ x, M.mem x ((inc s.2.1).up A) → OD M u a'.v x := by
  intro x hx
  obtain ⟨X,_,rfl⟩ := ((inc s.2.1).members _ _).mp hx
  exact localOD hu s X.property

theorem localCantor (ad : AD M) (hu : Ordinals M u)
    (s : Seed M u (IU823FO.degree a') t) {C : (model s.2.1).obj}
    (hc : Cantor (model s.2.1) C) : SmallUp (inc s.2.1) C := by
  haveI : ZF (model s.2.1) := modelZF _
  let J := inc s.2.1
  apply smallBits ad _ (membersOD hu s C)
  intro x hx
  obtain ⟨X,e,rfl⟩ := (J.members _ _).mp hx
  have m := J.mapUp ((hc _).mp e)
  rw [J.omega,twoUp J] at m
  exact m

theorem localPower (ad : AD M) (hu : Ordinals M u)
    (s : Seed M u (IU823FO.degree a') t) {A : (model s.2.1).obj}
    (h : SmallUp (inc s.2.1) A) : SmallUp (inc s.2.1) ((model s.2.1).power A) := by
  let N := model s.2.1
  haveI Z : ZF N := modelZF _
  let J := inc s.2.1
  apply smallFamily ad h _ (membersOD hu s _)
  intro x hx y hy
  obtain ⟨X,e,rfl⟩ := (J.members _ _).mp hx
  obtain ⟨Y,k,rfl⟩ := (J.members _ _).mp hy
  exact J.mem.mpr ((Z.power_spec ..).mp e _ k)

def LocalClosure {N M : Sets.{u}} (J : Inclusion N M) (C : N.obj) :=
  SmallUp J C ∧ (∀ A, SmallUp J A → SmallUp J (N.power A)) ∧
    (∀ A B, SmallUp J A → Product N A A B → SmallUp J B)

theorem localClosure (ad : AD M) (hu : Ordinals M u)
    (s : Seed M u (IU823FO.degree a') t) {C : (model s.2.1).obj}
    (hc : Cantor (model s.2.1) C) : LocalClosure (inc s.2.1) C := by
  haveI : ZF (model s.2.1) := modelZF _
  exact ⟨localCantor ad hu s hc,fun _ => localPower ad hu s,fun _ _ => SmallUp.square _⟩

end IU611.Hjorth
