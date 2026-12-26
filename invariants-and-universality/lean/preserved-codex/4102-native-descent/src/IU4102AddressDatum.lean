import IU4102UniformCodeLift
import IU4102TypedRankRecursion
import IU4102TagBanks
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def ParentCoord (P k r n : V) : Prop := ∃ z, val P k z ∧ pair z r n

def parentCoordF (P k r n : Nat) : F :=
  ex (both (valF (P+1) (k+1) 0) (pairF 0 (r+1) (n+1)))

theorem parentCoordS (s : Nat → V) (P k r n : Nat) :
    sat (parentCoordF P k r n) s ↔ ParentCoord (s P) (s k) (s r) (s n) := by
  simp only [parentCoordF,ParentCoord,exS,andS,valS,pairS,push]

/-- A partial physical parent address. Missing means root; a supplied
parent is a real node at a strictly earlier roster, indexed in local ω. -/
structure ParentPlan (w j P : V) : Prop where
  unique : ∀ k r n r' n', ParentCoord P k r n → ParentCoord P k r' n' → r = r' ∧ n = n'
  typed : ∀ k r n, ParentCoord P k r n → k ∈ w ∧ le r j ∧ n ∈ w

def ParentCode (M P R k j y : V) : Prop :=
  ∃ r n g x p, ParentCoord P k r n ∧ val R r g ∧ val g n x ∧
    TagTuple p r j x ∧ val M p y

def parentCodeF (M P R k j y : Nat) : F :=
  ex (ex (ex (ex (ex (both (parentCoordF (P+5) (k+5) 4 3) <|
    both (valF (R+5) 4 2) <| both (valF 2 3 1) <|
    both (tagTupleF 0 4 (j+5) 1) (valF (M+5) 0 (y+5)))))))

theorem parentCodeS (s : Nat → V) (M P R k j y : Nat) :
    sat (parentCodeF M P R k j y) s ↔ ParentCode (s M) (s P) (s R) (s k) (s j) (s y) := by
  simp only [parentCodeF,ParentCode,exS,andS,parentCoordS,valS,tagTupleS,push]

theorem parentCodeExists (H : ZF V) {w a L C E Q A M P R i j k : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (t : tower w a L C E Q)
    (A' : fam A (fun r => le r a)) (typeA : ∀ r z, val A r z → row C r z)
    (hM : fam M (LiftRecord C a))
    (eM : ∀ p z, val M p z ↔ LiftRecord C a p ∧ UniformLift w L A p z)
    (ia : le i a) (ji : j ∈ i) (p : ParentPlan w j P) (hR : fam R (el i))
    (good : ∀ r g, val R r g → RankedRoster w C r g) (child : ∃ r n, ParentCoord P k r n) :
    ∃ y, row C j y ∧ (∀ z, ParentCode M P R k j z ↔ z = y) := by
  obtain ⟨r,n,pn⟩ := child
  obtain ⟨_,rj,nw⟩ := p.typed k r n pn
  have ri : r ∈ i := rj.elim (fun e => (leOrd ha ia).1 j ji r e) (fun e => e.symm ▸ ji)
  obtain ⟨g,rg⟩ := total hR ri
  obtain ⟨x,nx⟩ := total (good r g rg) nw
  obtain ⟨v,zv⟩ := tupleExists H r j x
  have ja : le j a := .inl (subOfLe ha ia j ji)
  have xb := (typed (good r g rg) nx).2
  obtain ⟨y,vy⟩ := total hM ⟨r,j,x,rj,ja,xb,zv⟩
  obtain ⟨_,c,i',p',zv',y'⟩ := (eM v y).mp vy
  obtain ⟨ec,ei,ep⟩ := tupleInj zv' zv
  subst c; subst i'; subst p'
  have yc := (liftOutputCorrect H hw ha lad t A' typeA rj ja xb xb y' y').1
  refine ⟨y,yc,fun z => ⟨?_,fun e => ⟨r,n,g,x,v,pn,rg,nx,zv,e.symm ▸ vy⟩⟩⟩
  rintro ⟨r',n',g',x',v',pn',rg',nx',tv',vz⟩
  obtain ⟨er,en⟩ := p.unique k r' n' r n pn' pn
  subst r'; subst n'
  have e := unique hR rg' rg
  subst g'
  have e := unique (good _ _ rg) nx' nx
  subst x'
  have e := tupleEq H tv' zv
  subst v'
  exact unique hM vz vy

def SlotMarker (M P R g h d k j z : V) : Prop :=
  ((¬ ∃ r n, ParentCoord P k r n) ∧ ParentMarker g h d none z) ∨
    ∃ v, ParentCode M P R k j v ∧ ParentMarker g h d (some v) z

def markerRootF (h d z : Nat) : F :=
  ex (both (valF (h+1) (d+1) 0) (valF (h+1) 0 (z+1)))

def markerChildF (g h v z : Nat) : F :=
  ex (both (valF (g+1) (v+1) 0) (valF (h+1) 0 (z+1)))

theorem markerRootS (s : Nat → V) (g h d z : Nat) :
    sat (markerRootF h d z) s ↔ ParentMarker (s g) (s h) (s d) none (s z) := by
  simp only [markerRootF,exS,andS,valS,push]
  constructor
  · rintro ⟨x,dx,xz⟩
    exact .root dx xz
  · intro hr
    cases hr with
    | root u v => exact ⟨_,u,v⟩

theorem markerChildS (s : Nat → V) (g h d v z : Nat) :
    sat (markerChildF g h v z) s ↔ ParentMarker (s g) (s h) (s d) (some (s v)) (s z) := by
  simp only [markerChildF,exS,andS,valS,push]
  constructor
  · rintro ⟨x,vx,xz⟩
    exact .child vx xz
  · intro hc
    cases hc with
    | child u v' => exact ⟨_,u,v'⟩

def slotMarkerF (M P R g h d k j z : Nat) : F :=
  alt (both (.imp (ex (ex (parentCoordF (P+2) (k+2) 1 0))) .bot) (markerRootF h d z))
    (ex (both (parentCodeF (M+1) (P+1) (R+1) (k+1) (j+1) 0)
      (markerChildF (g+1) (h+1) 0 (z+1))))

theorem slotMarkerS (s : Nat → V) (M P R g h d k j z : Nat) :
    sat (slotMarkerF M P R g h d k j z) s ↔
      SlotMarker (s M) (s P) (s R) (s g) (s h) (s d) (s k) (s j) (s z) := by
  simp only [slotMarkerF,SlotMarker,orS,andS,sat,exS,parentCoordS,parentCodeS,
    markerRootS (g := g),markerChildS (d := d+1),push,Not]

theorem markerUnique {C E j g h d : V} {p : Option V} {y z : V}
    (t : BinaryRankTags C E j g h) (ym : ParentMarker g h d p y)
    (zm : ParentMarker g h d p z) : y = z := by
  cases ym with
  | root dy yy =>
    cases zm with
    | root dz zz => exact unique t.second yy ((unique t.second dz dy) ▸ zz)
  | child py yy =>
    cases zm with
    | child pz zz => exact unique t.second yy ((unique t.first pz py) ▸ zz)

theorem slotMarkerExists (H : ZF V) {w a L C E Q A M P R i j k g h d : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (t : tower w a L C E Q)
    (A' : fam A (fun r => le r a)) (typeA : ∀ r z, val A r z → row C r z)
    (hM : fam M (LiftRecord C a))
    (eM : ∀ p z, val M p z ↔ LiftRecord C a p ∧ UniformLift w L A p z)
    (ia : le i a) (ji : j ∈ i) (p : ParentPlan w j P) (hR : fam R (el i))
    (good : ∀ r f, val R r f → RankedRoster w C r f)
    (tag : BinaryRankTags C E j g h) (cd : row C j d) :
    ∃ y, row C j y ∧ ∀ z, SlotMarker M P R g h d k j z ↔ z = y := by
  by_cases has : ∃ r n, ParentCoord P k r n
  · obtain ⟨v,cv,ev⟩ := parentCodeExists H hw ha lad t A' typeA hM eM ia ji p hR good has
    obtain ⟨y,m,cy⟩ := parentMarkerExists tag cd (show ParentIn C j (some v) from cv)
    refine ⟨y,cy,fun z => ⟨?_,fun ez => .inr ⟨v,(ev v).mpr rfl,ez.symm ▸ m⟩⟩⟩
    rintro (⟨no,_⟩|⟨v',ev',h'⟩)
    · exact (no has).elim
    · have vv := (ev v').mp ev'
      subst v'
      exact markerUnique tag h' m
  · obtain ⟨y,m,cy⟩ := parentMarkerExists tag cd (p := none) trivial
    refine ⟨y,cy,fun z => ⟨?_,fun ez => .inl ⟨has,ez.symm ▸ m⟩⟩⟩
    rintro (⟨_,h'⟩|⟨_,pc,_⟩)
    · exact markerUnique tag h' m
    · obtain ⟨r,n,_,_,_,pn,_,_,_,_⟩ := pc
      exact (has ⟨r,n,pn⟩).elim

end IU4102.Native
