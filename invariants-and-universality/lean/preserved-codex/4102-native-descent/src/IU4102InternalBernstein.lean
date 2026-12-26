import IU4102PhysicalLayout
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def BornOutside (g x : V) : Prop := ¬ ∃ y, val g y x
def bornOutsideF (g x : Nat) : F := .imp (ex (valF (g+1) 0 (x+1))) .bot

theorem bornOutsideS (s : Nat → V) (g x : Nat) :
    sat (bornOutsideF g x) s ↔ BornOutside (s g) (s x) := by
  simp only [bornOutsideF,BornOutside,sat,exS,valS,push,Not]

def BernsteinClosed (A f g S : V) : Prop :=
  (∀ x, x ∈ A → BornOutside g x → x ∈ S) ∧
  ∀ x y z, x ∈ S → val f x y → val g y z → z ∈ S

def bernsteinClosedF (A f g S : Nat) : F :=
  both (.all (.imp (.mem 0 (A+1)) (.imp (bornOutsideF (g+1) 0) (.mem 0 (S+1)))))
    (.all (.all (.all (.imp (.mem 2 (S+3)) (.imp (valF (f+3) 2 1)
      (.imp (valF (g+3) 1 0) (.mem 0 (S+3))))))))

theorem bernsteinClosedS (s : Nat → V) (A f g S : Nat) :
    sat (bernsteinClosedF A f g S) s ↔ BernsteinClosed (s A) (s f) (s g) (s S) := by
  simp only [bernsteinClosedF,BernsteinClosed,andS,sat,bornOutsideS,valS,push]

def BernsteinCore (A f g x : V) : Prop :=
  ∀ S, BernsteinClosed A f g S → x ∈ S

def bernsteinCoreF (A f g x : Nat) : F :=
  .all (.imp (bernsteinClosedF (A+1) (f+1) (g+1) 0) (.mem (x+1) 0))

theorem bernsteinCoreS (s : Nat → V) (A f g x : Nat) :
    sat (bernsteinCoreF A f g x) s ↔ BernsteinCore (s A) (s f) (s g) (s x) := by
  simp only [bernsteinCoreF,BernsteinCore,sat,bernsteinClosedS,push]

theorem bernsteinCoreStarts {A f g x : V} (hx : x ∈ A) (hg : BornOutside g x) :
    BernsteinCore A f g x := fun _ h => h.1 x hx hg

theorem bernsteinCoreSteps {A f g x y z : V} (hx : BernsteinCore A f g x)
    (fy : val f x y) (gz : val g y z) : BernsteinCore A f g z :=
  fun S h => h.2 x y z (hx S h) fy gz

theorem bernsteinCoreBack (H : ZF V) {A f g y x B : V}
    (_gf : maps f A B) (gg : maps g B A) (hx : BernsteinCore A f g x) (gx : val g y x) :
    ∃ z q, BernsteinCore A f g z ∧ val f z q ∧ val g q x := by
  apply Classical.byContradiction
  intro fail
  obtain ⟨S,es⟩ := sep H A (fun z => BernsteinCore A f g z ∧ z ≠ x)
    (both (bernsteinCoreF 1 2 3 0) (.imp (.eq 0 4) .bot))
    (push A (push f (push g fun _ => x))) (by intro; simp only [andS,bernsteinCoreS,sat,push,Ne,Not])
  have cl : BernsteinClosed A f g S := by
    constructor
    · intro z za o
      exact (es z).mpr ⟨za,bernsteinCoreStarts za o,fun e => o ⟨y,e.symm ▸ gx⟩⟩
    · intro z q t zs fq gt
      have ⟨_,cz,_⟩ := (es z).mp zs
      exact (es t).mpr ⟨(typed gg gt).2,bernsteinCoreSteps cz fq gt,fun e =>
        fail ⟨z,q,cz,fq,e ▸ gt⟩⟩
  exact ((es x).mp (hx S cl)).2.2 rfl

def BernsteinValue (A f g x y : V) : Prop :=
  (BernsteinCore A f g x ∧ val f x y) ∨ (¬ BernsteinCore A f g x ∧ val g y x)

def bernsteinValueF (A f g x y : Nat) : F :=
  alt (both (bernsteinCoreF A f g x) (valF f x y))
    (both (.imp (bernsteinCoreF A f g x) .bot) (valF g y x))

theorem bernsteinValueS (s : Nat → V) (A f g x y : Nat) :
    sat (bernsteinValueF A f g x y) s ↔ BernsteinValue (s A) (s f) (s g) (s x) (s y) := by
  simp only [bernsteinValueF,BernsteinValue,orS,andS,bernsteinCoreS,valS,sat,Not]

/-- Internal Cantor–Schröder–Bernstein with its definable, unique graph:
the two injections need not be chosen from any larger family. -/
theorem internalBernstein (H : ZF V) {A B f g : V}
    (gf : maps f A B) (ig : inj g) (gg : maps g B A) (if' : inj f) :
    ∃ h, maps h A B ∧ inj h ∧ onto h (el B) ∧
      ∀ x y, val h x y ↔ x ∈ A ∧ BernsteinValue A f g x y := by
  obtain ⟨h,gh,eh⟩ := makeGraph (A := el A) (B := el B) H ⟨A,fun _ => Iff.rfl⟩
    (BernsteinValue A f g) (ex (both (pairF 1 2 0) (bernsteinValueF 3 4 5 2 0)))
    (push A (push f fun _ => g)) (by intros; simp only [exS,andS,pairS,bernsteinValueS,push])
    (by
      rintro x y _ (⟨_,fy⟩|⟨_,gy⟩)
      · exact (typed gf fy).2
      · exact (typed gg gy).1)
    (by
      intro x xa
      by_cases cx : BernsteinCore A f g x
      · obtain ⟨y,xy⟩ := total gf xa
        refine ⟨y,fun z => ⟨?_,fun e => .inl ⟨cx,e.symm ▸ xy⟩⟩⟩
        rintro (⟨_,xz⟩|⟨nc,_⟩)
        · exact unique gf xz xy
        · exact (nc cx).elim
      · have h' : ∃ y, val g y x := Classical.byContradiction fun k => cx (bernsteinCoreStarts xa k)
        obtain ⟨y,yx⟩ := h'
        refine ⟨y,fun z => ⟨?_,fun e => .inr ⟨cx,e.symm ▸ yx⟩⟩⟩
        rintro (⟨c,_⟩|⟨_,zx⟩)
        · exact (cx c).elim
        · exact ig z y x zx yx)
  refine ⟨h,gh,?_,?_,eh⟩
  · intro x z y xy zy
    rcases ((eh x y).mp xy).2 with ⟨c,fx⟩|⟨c,gx⟩ <;>
      rcases ((eh z y).mp zy).2 with ⟨c',fz⟩|⟨c',gz⟩
    · exact if' x z y fx fz
    · exact (c' (bernsteinCoreSteps c fx gz)).elim
    · exact (c (bernsteinCoreSteps c' fz gx)).elim
    · exact unique gg gx gz
  · intro y yb
    obtain ⟨x,yx⟩ := total gg yb
    by_cases cx : BernsteinCore A f g x
    · obtain ⟨z,t,cz,fz,gt⟩ := bernsteinCoreBack H gf gg cx yx
      have eq := ig t y x gt yx
      subst t
      exact ⟨z,(eh z y).mpr ⟨(typed gf fz).1,.inl ⟨cz,fz⟩⟩⟩
    · exact ⟨x,(eh x y).mpr ⟨(typed gg yx).2,.inr ⟨cx,yx⟩⟩⟩

end IU4102.Native
