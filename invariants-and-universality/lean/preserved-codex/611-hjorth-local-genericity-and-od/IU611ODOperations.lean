import IU611OracleHierarchy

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

abbrev OD (M : Sets.{u}) [ZF M] (u v x : M.obj) := RelativeOD M u v x

theorem ordinalOD (u v : M.obj) (o : M.Ordinal x) : OD M u v x := by
  have d : Pure (Frame.more M u v x) (fun y => y = x) :=
    Pure.eq (x:=id) (y:=fun _ => x) ⟨0,fun _ => rfl⟩ ⟨3,fun _ => rfl⟩
  exact reflectWithOrdinal o d (fun _ => Iff.rfl)

theorem expressOD (u v : M.obj) (o : Expressible M x) : OD M u v x := by
  obtain ⟨i,k,e⟩ := o
  have d : Pure (Frame.more M u v i) (Interpret M i) :=
    Pure.interpret (i:=fun _ => i) (x:=id) ⟨3,fun _ => rfl⟩ ⟨0,fun _ => rfl⟩
  exact reflectWithOrdinal k d (fun _ => ⟨fun g => g.unique e,fun q => q.symm ▸ e⟩)

theorem leftOD (u v : M.obj) : OD M u v u := by
  have d : Pure (Frame.more M u v M.empty) (fun y => y = u) :=
    Pure.eq (x:=id) (y:=fun _ => u) ⟨0,fun _ => rfl⟩ ⟨1,fun _ => rfl⟩
  exact reflectWithOrdinal (emptyOrdinal M) d (fun _ => Iff.rfl)

theorem rightOD (u v : M.obj) : OD M u v v := by
  have d : Pure (Frame.more M u v M.empty) (fun y => y = v) :=
    Pure.eq (x:=id) (y:=fun _ => v) ⟨0,fun _ => rfl⟩ ⟨2,fun _ => rfl⟩
  exact reflectWithOrdinal (emptyOrdinal M) d (fun _ => Iff.rfl)

def PureTwo (M : Sets.{u}) (P : M.obj → M.obj → Prop) :=
  ∀ {α : Type u} {E : Frame M α} {x y : α → M.obj}, Var E x → Var E y →
    Pure E (fun z => P (x z) (y z))

def PureThree (M : Sets.{u}) (P : M.obj → M.obj → M.obj → Prop) :=
  ∀ {α : Type u} {E : Frame M α} {x y w : α → M.obj}, Var E x → Var E y → Var E w →
    Pure E (fun z => P (x z) (y z) (w z))

theorem odFrom (h : OD M u v a) {P : M.obj → M.obj → Prop}
    (d : PureTwo M P) (e : ∀ y, P a y ↔ y = x) : OD M u v x := by
  obtain ⟨i,o,p⟩ := ordinalDecoding.mp h
  let E := Frame.more M u v i
  have hu : Var E (fun _ => u) := ⟨1,fun _ => rfl⟩
  have hv : Var E (fun _ => v) := ⟨2,fun _ => rfl⟩
  have hi : Var E (fun _ => i) := ⟨3,fun _ => rfl⟩
  have hy : Var E id := ⟨0,fun _ => rfl⟩
  have defn : Pure E (fun y => ∃ t, EvalOD M u v i t ∧ P t y) := by
    repeat' first | apply Pure.evalOD | apply d | pureStep
  apply reflectWithOrdinal o defn
  intro y
  constructor
  · rintro ⟨_,k,g⟩
    obtain rfl := k.functional p
    exact (e _).mp g
  exact fun k => ⟨_,p,(e _).mpr k⟩

theorem odFromTwo (h : OD M u v a) (k : OD M u v b)
    {P : M.obj → M.obj → M.obj → Prop} (d : PureThree M P)
    (e : ∀ y, P a b y ↔ y = x) : OD M u v x := by
  obtain ⟨i,o,p⟩ := ordinalDecoding.mp h
  obtain ⟨j,l,q⟩ := ordinalDecoding.mp k
  obtain ⟨w,ow,g⟩ := encodeExists o l
  let E := Frame.more M u v w
  have hu : Var E (fun _ => u) := ⟨1,fun _ => rfl⟩
  have hv : Var E (fun _ => v) := ⟨2,fun _ => rfl⟩
  have hw : Var E (fun _ => w) := ⟨3,fun _ => rfl⟩
  have hy : Var E id := ⟨0,fun _ => rfl⟩
  have defn : Pure E (fun y => ∃ i j a b, Encode M i j w ∧ EvalOD M u v i a ∧
      EvalOD M u v j b ∧ P a b y) := by
    repeat' first | apply Pure.encode | apply Pure.evalOD | apply d | pureStep
  apply reflectWithOrdinal ow defn
  intro y
  constructor
  · rintro ⟨_,_,_,_,m,n,s,t⟩
    obtain ⟨rfl,rfl⟩ := m.inj g
    obtain rfl := n.functional p
    obtain rfl := s.functional q
    exact (e _).mp t
  exact fun t => ⟨_,_,_,_,g,p,q,(e _).mpr t⟩

theorem orderedOD (h : OD M u v a) (k : OD M u v b) : OD M u v (M.ordered a b) :=
  odFromTwo h k (P:=fun a b y => y = M.ordered a b)
    (fun x y w => Pure.op w x y) (fun _ => Iff.rfl)

theorem odFromThree (h : OD M u v a) (k : OD M u v b) (l : OD M u v c)
    {P : M.obj → M.obj → M.obj → M.obj → Prop}
    (d : ∀ {α : Type u} {E : Frame M α} {x y w t : α → M.obj}, Var E x → Var E y →
      Var E w → Var E t → Pure E (fun z => P (x z) (y z) (w z) (t z)))
    (e : ∀ y, P a b c y ↔ y = x) : OD M u v x := by
  apply odFromTwo (orderedOD h k) l (P:=fun z c y => ∃ a b, z = M.ordered a b ∧ P a b c y)
  · intro α E X Y W hx hy hw
    repeat' first | apply d | pureStep
  intro y
  constructor
  · rintro ⟨_,_,m,p⟩
    obtain ⟨rfl,rfl⟩ := orderedEq.mp m
    exact (e _).mp p
  exact fun t => ⟨_,_,rfl,(e _).mpr t⟩

end IU611.Hjorth
