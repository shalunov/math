import IU4101ChartBank
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101.Charts
open IU4102 IU4102.Native IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

def Read (J z o f j y : V) := ∃ n b r, At J z o n b j ∧ val f y r ∧ val r n b
def readF (J z o f j y : Nat) :=
  ex (ex (ex (both (atF (J+3) (z+3) (o+3) 2 1 (j+3))
    (both (valF (f+3) (y+3) 0) (valF 0 2 1)))))
theorem readS (s : Nat → V) (J z o f j y : Nat) :
    sat (readF J z o f j y) s ↔ Read (s J) (s z) (s o) (s f) (s j) (s y) := by
  simp only [readF,Read,exS,andS,atS,valS,push]

def Shows (w J z o f T : V) := ∀ j y, j ∈ w → (row T j y ↔ Read J z o f j y)

def Level (J z o n j : V) := ∃ b, Bits b ∧ At J z o n b j
def Conflict (J z o j k : V) :=
  ∃ n b c, At J z o n b j ∧ At J z o n c k ∧ (¬ Bits b ∨ b ≠ c)
def levelF (J z o n j : Nat) :=
  ex (both (binaryF 0) (atF (J+1) (z+1) (o+1) (n+1) 0 (j+1)))
def conflictF (J z o j k : Nat) := ex <| ex <| ex <|
  both (atF (J+3) (z+3) (o+3) 2 1 (j+3)) <|
    both (atF (J+3) (z+3) (o+3) 2 0 (k+3))
      (alt (.imp (binaryF 1) .bot) (.imp (.eq 1 0) .bot))
theorem levelS (s : Nat → V) (J z o n j : Nat) :
    sat (levelF J z o n j) s ↔ Level (s J) (s z) (s o) (s n) (s j) := by
  simp only [levelF,Level,exS,andS,binaryS,atS,push]
  rfl
theorem conflictS (s : Nat → V) (J z o j k : Nat) :
    sat (conflictF J z o j k) s ↔ Conflict (s J) (s z) (s o) (s j) (s k) := by
  simp only [conflictF,Conflict,exS,andS,binaryS,atS,orS,sat,push]
  rfl

structure Tables (w J z o N K : V) : Prop where
  left : Matrix w N
  right : Matrix w K
  level : ∀ n j, val N n j ↔ Level J z o n j
  clash : ∀ j k, val K j k ↔ Conflict J z o j k

theorem tablesExist (H : ZF V) {w J z o : V} (g : Grid w J z o) :
    ∃ N K, Tables w J z o N K := by
  obtain ⟨N,m,n⟩ := matrixSet H w (Level J z o)
    (ex (ex (both (.mem 1 3) (both (.mem 0 3) (both (pairF 2 1 0) (levelF 4 5 6 1 0))))))
    (push w (push J (push z fun _ => o)))
    (by intro; simp only [exS,andS,sat,pairS,levelS,push])
  obtain ⟨K,t,u⟩ := matrixSet H w (Conflict J z o)
    (ex (ex (both (.mem 1 3) (both (.mem 0 3) (both (pairF 2 1 0) (conflictF 4 5 6 1 0))))))
    (push w (push J (push z fun _ => o)))
    (by intro; simp only [exS,andS,sat,pairS,conflictS,push])
  refine ⟨N,K,m,t,fun i j => (n i j).trans ⟨fun h => h.2.2,?_⟩,
    fun i j => (u i j).trans ⟨fun h => h.2.2,?_⟩⟩
  · rintro ⟨b,h,a⟩
    exact ⟨(g.typedAt a).1,(g.typedAt a).2.2,b,h,a⟩
  · rintro ⟨a,b,c,l,r,s⟩
    exact ⟨(g.typedAt l).2.2,(g.typedAt r).2.2,a,b,c,l,r,s⟩

def TestSet (Y J z o f j U : V) := ∀ y, y ∈ U ↔ y ∈ Y ∧ Read J z o f j y
def testSetF (Y J z o f j U : Nat) : F :=
  .all (iffF (.mem 0 (U+1)) (both (.mem 0 (Y+1)) (readF (J+1) (z+1) (o+1) (f+1) (j+1) 0)))
theorem testSetS (s : Nat → V) (Y J z o f j U : Nat) :
    sat (testSetF Y J z o f j U) s ↔ TestSet (s Y) (s J) (s z) (s o) (s f) (s j) (s U) := by
  simp only [testSetF,TestSet,iffS,andS,sat,readS,push]

theorem readBit {w J z o C c f y r n b d : V} (g : Grid w J z o) (a : Iso C z c f)
    (k : At J z o n b d) (v : val f y r) : Read J z o f d y ↔ val r n b := by
  refine ⟨?_,fun l => ⟨n,b,r,k,v,l⟩⟩
  rintro ⟨u,t,r',m,l,h⟩
  obtain ⟨rfl,rfl⟩ := g.components m k
  exact (unique a.1 l v) ▸ h

theorem testsExist (H : ZF V) {w J z o C c f Y : V}
    (g : Grid w J z o) (a : Iso C z c f) (car : ∀ y, y ∈ Y ↔ row C c y)
    (base : ∀ x, row C z x ↔ graph x (el w) Bits) :
    ∃ T, Basic w Y T ∧ Shows w J z o f T := by
  obtain ⟨T,m,u⟩ := makeGraph (A := el w) (B := fun U => sub U Y)
    H ⟨w,fun _ => Iff.rfl⟩ (TestSet Y J z o f)
    (ex (both (pairF 1 2 0) (testSetF 3 4 5 6 7 2 0)))
    (push Y (push J (push z (push o fun _ => f))))
    (by intros; simp only [exS,andS,pairS,testSetS,push])
    (fun _ _ _ l y p => ((l y).mp p).1) (by
      intro j _
      obtain ⟨U,h⟩ := sep H Y (Read J z o f j) (readF 1 2 3 4 5 0)
        (push J (push z (push o (push f fun _ => j))))
        (by intro; simp only [readS,push])
      exact ⟨U,fun W => ⟨fun t => ext H fun y => (t y).trans (h y).symm,
        fun e => e.symm ▸ (show TestSet Y J z o f j U from h)⟩⟩)
  have sh : Shows w J z o f T := by
    intro j y jw
    constructor
    · rintro ⟨W,v,p⟩
      exact ((((u _ _).mp v).2 y).mp p).2
    · rintro ⟨n,b,r,l,k,h⟩
      obtain ⟨U,p⟩ := total m jw
      exact ⟨U,p,(((u _ _).mp p).2 y).mpr ⟨(car y).mpr (typed a.1 k).1,n,b,r,l,k,h⟩⟩
  refine ⟨T,⟨m,?_,?_⟩,sh⟩
  · intro x hx
    obtain ⟨r,xr⟩ := total a.1 ((car x).mp hx)
    have gr := (base r).mp (typed a.1 xr).2
    obtain ⟨b,l⟩ := total gr g.zw
    obtain ⟨d,k⟩ := g.index H g.zw (g.bitW H (typed gr l).2)
    have dw := (g.typedAt k).2.2
    exact ⟨d,dw,(sh d x dw).mpr ⟨z,b,r,k,xr,l⟩⟩
  · intro x y hx hy same
    obtain ⟨r,xr⟩ := total a.1 ((car x).mp hx)
    obtain ⟨s,ys⟩ := total a.1 ((car y).mp hy)
    have gr := (base r).mp (typed a.1 xr).2
    have gs := (base s).mp (typed a.1 ys).2
    have eq : r = s := by
      apply sameGraph H gr gs
      intro n b c v l
      obtain ⟨j,k⟩ := g.index H (typed gr v).1 (g.bitW H (typed gr v).2)
      have jw := (g.typedAt k).2.2
      have q := (same j jw).mp ((sh j x jw).mpr ⟨n,b,r,k,xr,v⟩)
      exact unique gs ((readBit g a k ys).mp ((sh j y jw).mp q)) l
    exact a.2.1 x y s (eq ▸ xr) ys

theorem actualDictionary (H : ZF V) {w J z o C c f N K T : V}
    (g : Grid w J z o) (a : Iso C z c f)
    (base : ∀ x, row C z x ↔ graph x (el w) Bits)
    (tables : Tables w J z o N K) (sh : Shows w J z o f T) :
    Dictionary w N K C c T := by
  intro r sr
  constructor
  · intro ok
    have okBit (n b j : V) (idx : At J z o n b j) (jr : j ∈ r) : Bits b := by
      apply Classical.byContradiction
      intro bad
      exact ok.2 j j (sr j jr) (sr j jr) ((tables.clash j j).mpr
        ⟨n,b,b,idx,idx,.inl bad⟩) jr jr
    obtain ⟨x,gx,h⟩ := makeGraph (A := el w) (B := Bits)
      H ⟨w,fun _ => Iff.rfl⟩ (fun n b => ∃ j, At J z o n b j ∧ j ∈ r)
      (ex (both (pairF 1 2 0) (ex (both (atF 4 5 6 3 1 0) (.mem 0 7)))))
      (push J (push z (push o fun _ => r)))
      (by intros; simp only [exS,andS,pairS,atS,sat,push])
      (fun n b _ ⟨j,k,l⟩ => okBit n b j k l) (by
        intro n nw
        obtain ⟨j,jw,k,l⟩ := ok.1 n nw
        obtain ⟨b,_,m⟩ := (tables.level n j).mp k
        refine ⟨b,fun d => ⟨?_,fun e => ⟨j,e.symm ▸ m,l⟩⟩⟩
        rintro ⟨p,i,hp⟩
        exact Classical.byContradiction fun bad => ok.2 p j (sr p hp) jw
          ((tables.clash p j).mpr ⟨n,d,b,i,m,.inr bad⟩) hp l)
    obtain ⟨y,v⟩ := a.2.2 x ((base _).mpr gx)
    refine ⟨y,(typed a.1 v).1,?_⟩
    intro j jw
    obtain ⟨n,b,k⟩ := g.unpair jw
    refine (sh j y jw).trans ((readBit g a k v).trans ((h n b).trans ?_))
    exact ⟨fun ⟨_,p,l,m⟩ => (g.slot H l k) ▸ m,
      fun m => ⟨(g.typedAt k).1,j,k,m⟩⟩
  · rintro ⟨y,hy,e⟩
    obtain ⟨x,v⟩ := total a.1 hy
    have gx := (base _).mp (typed a.1 v).2
    have get (n b j : V) (k : At J z o n b j) (l : j ∈ r) : val x n b :=
      (readBit g a k v).mp ((sh j y (sr j l)).mp ((e j (sr j l)).mpr l))
    constructor
    · intro n nw
      obtain ⟨b,hb⟩ := total gx nw
      have bit := (typed gx hb).2
      obtain ⟨j,l⟩ := g.index H nw (g.bitW H bit)
      have jw := (g.typedAt l).2.2
      exact ⟨j,jw,(tables.level n j).mpr ⟨b,bit,l⟩,(e j jw).mp
        ((sh j y jw).mpr ⟨n,b,x,l,v,hb⟩)⟩
    · intro j k _ _ p m h
      obtain ⟨n,b,c,l,q,r'⟩ := (tables.clash _ _).mp p
      have vb := get n b j l m
      exact r'.elim (fun neg => neg (typed gx vb).2) (fun ne => ne (unique gx vb (get n c k q h)))
end IU4101.Charts
