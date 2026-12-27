import IU4101Boxes
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101.Charts
open IU4102 IU4102.Native IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]
universe v
variable {U : Type v} [Membership U U] {i : U → V}

theorem atUp (e : Initial i) {J z o k n d : U} (p : At J z o k n d) :
    At (i J) (i z) (i o) (i k) (i n) (i d) := by
  obtain ⟨t,m,l,r⟩ := p
  exact ⟨i t,e.valUp m,e.valUp l,e.valUp r⟩

theorem atBack (e : Initial i) {J z o : U} {k n d : V} (p : At (i J) (i z) (i o) k n d) :
    ∃ a b c, At J z o a b c ∧ i a = k ∧ i b = n ∧ i c = d := by
  obtain ⟨t,m,l,r⟩ := p
  obtain ⟨s,c,ms,rfl,rfl⟩ := e.back m
  obtain ⟨a,la,rfl⟩ := e.value l
  obtain ⟨b,rb,rfl⟩ := e.value r
  exact ⟨a,b,c,⟨s,ms,la,rb⟩,rfl,rfl,rfl⟩

theorem bitsAbs (e : Initial i) (b : U) : Bits (i b) ↔ Bits b := by
  refine or_congr (e.voidAbs b) ⟨?_,fun ⟨z,p,s⟩ =>
    ⟨i z,(e.voidAbs z).mpr p,(e.succAbs z b).mpr s⟩⟩
  rintro ⟨z,p,s⟩
  obtain ⟨y,m,rfl⟩ := e.succBack s
  exact ⟨y,(e.voidAbs y).mp p,m⟩

theorem tablesUp (e : Initial i) {w J z o N K : U} (t : Tables w J z o N K) :
    Tables (i w) (i J) (i z) (i o) (i N) (i K) := by
  refine ⟨e.matrixUp t.left,e.matrixUp t.right,?_,?_⟩
  · intro n j
    constructor
    · intro p
      obtain ⟨u,v,h,rfl,rfl⟩ := e.back p
      obtain ⟨b,k,m⟩ := (t.level u v).mp h
      exact ⟨i b,(bitsAbs e b).mpr k,atUp e m⟩
    · rintro ⟨b,k,m⟩
      obtain ⟨u,a,v,h,rfl,rfl,rfl⟩ := atBack e m
      exact e.valUp ((t.level u v).mpr ⟨a,(bitsAbs e a).mp k,h⟩)
  · intro j k
    constructor
    · intro p
      obtain ⟨u,v,h,rfl,rfl⟩ := e.back p
      obtain ⟨n,b,c,l,r,q⟩ := (t.clash u v).mp h
      exact ⟨i n,i b,i c,atUp e l,atUp e r,
        q.imp (fun m => mt (bitsAbs e b).mp m) (fun m => mt (e.one b c) m)⟩
    · rintro ⟨n,b,c,l,r,q⟩
      obtain ⟨m,a,u,s,rfl,rfl,rfl⟩ := atBack e l
      obtain ⟨p,d,v,y,g,rfl,rfl⟩ := atBack e r
      have pm := e.one p m g
      subst p
      exact e.valUp ((t.clash u v).mpr ⟨m,a,d,s,y,
        q.imp (fun t' => mt (bitsAbs e a).mpr t') (fun t' => mt (congrArg i) t')⟩)

def ExtendsAt (F₀ F₁ k : V) := ∀ f g x y, val F₀ k f → val F₁ k g → val f x y → val g x y
def extendsAtF (F₀ F₁ k : Nat) : F := .all <| .all <| .all <| .all <|
  .imp (valF (F₀+4) (k+4) 3) <| .imp (valF (F₁+4) (k+4) 2) <|
    .imp (valF 3 1 0) (valF 2 1 0)
theorem extendsAtS (s : Nat → V) (F₀ F₁ k : Nat) :
    sat (extendsAtF F₀ F₁ k) s ↔ ExtendsAt (s F₀) (s F₁) (s k) := by
  simp only [extendsAtF,ExtendsAt,valS,sat,push]
end IU4101.Charts
