import IU4102RootDescendant
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def MaskAt (E r f g k : V) : Prop :=
  ∃ x l y, val g k x ∧ val f l y ∧ rel E r x y

def maskAtF (E r f g k : Nat) : F :=
  ex <| ex <| ex <| both (valF (g+3) (k+3) 2) <|
    both (valF (f+3) 1 0) (relF (E+3) (r+3) 2 0)

theorem maskAtS (s : Nat → V) (E r f g k : Nat) :
    sat (maskAtF E r f g k) s ↔ MaskAt (s E) (s r) (s f) (s g) (s k) := by
  simp only [maskAtF,MaskAt,exS,andS,valS,relS,push]

def EncodedMask (w E r f g S : V) : Prop := ∀ k, k ∈ S ↔ k ∈ w ∧ MaskAt E r f g k

theorem actualSuccessorMask (H : ZF V) (w E r f g : V) :
    ∃ S, EncodedMask w E r f g S := by
  exact sep H w (MaskAt E r f g) (maskAtF 1 2 3 4 0)
    (push E (push r (push f fun _ => g))) (by intro; simp only [maskAtS,push])

def CodeInclusion (E r f f' : V) : Prop :=
  ∀ l y, val f l y → ∃ l' y', val f' l' y' ∧ rel E r y y'

def RosterCovers (E r f g : V) : Prop :=
  ∀ l y, val f l y → ∃ k x, val g k x ∧ rel E r x y

/-- A physical predecessor list that covers the source members carries
exactly their classes in a mask. Mutually matching or repeated source
members cause no extra classes or positional choices. -/
theorem successorMaskInclusion (H : ZF V) {w a L C E Q r f f' g g' S T : V}
    (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ra : le r a) (hg : RankedRoster w C r g) (hg' : RankedRoster w C r g')
    (mask : EncodedMask w E r f g S) (mask' : EncodedMask w E r f' g' T)
    (cover : RosterCovers E r f g) :
    SelectedMatch E r S T g g' →
      CodeInclusion E r f f' := by
  intro incl l y ly
  obtain ⟨k,x,kx,xy⟩ := cover l y ly
  obtain ⟨j,t,jt,gt,xt⟩ := incl k x ((mask k).mpr ⟨(typed hg kx).1,x,l,y,kx,ly,xy⟩) kx
  obtain ⟨t',m,y',gt',m',ty'⟩ := ((mask' j).mp jt).2
  have e := unique hg' gt' gt
  subst t'
  have eq := towerEquiv H tw lad ha ra
  exact ⟨m,y',m',eq.2.2 y x y' (eq.2.1 x y xy) (eq.2.2 x t y' xt ty')⟩

theorem successorMaskPreserves (H : ZF V) {w a L C E Q r f f' g g' S T : V}
    (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ra : le r a) (hg : RankedRoster w C r g) (hg' : RankedRoster w C r g')
    (mask : EncodedMask w E r f g S) (mask' : EncodedMask w E r f' g' T)
    (cover' : RosterCovers E r f' g') :
    CodeInclusion E r f f' → SelectedMatch E r S T g g' := by
  intro incl k x kS kx
  obtain ⟨t,l,y,kg,ly,ty⟩ := ((mask k).mp kS).2
  have e := unique hg kg kx
  subst t
  obtain ⟨l',y',l'y',yy'⟩ := incl l y ly
  obtain ⟨j,t,jt,ty'⟩ := cover' l' y' l'y'
  have eq := towerEquiv H tw lad ha ra
  exact ⟨j,t,(mask' j).mpr ⟨(typed hg' jt).1,t,l',y',jt,l'y',ty'⟩,jt,
    eq.2.2 x y' t (eq.2.2 x y y' ty yy') (eq.2.1 t y' ty')⟩

theorem successorMaskExact (H : ZF V) {w a L C E Q r f f' g g' S T : V}
    (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ra : le r a) (hg : RankedRoster w C r g) (hg' : RankedRoster w C r g')
    (mask : EncodedMask w E r f g S) (mask' : EncodedMask w E r f' g' T)
    (cover : RosterCovers E r f g) (cover' : RosterCovers E r f' g') :
    SelectedMatch E r S T g g' ↔ CodeInclusion E r f f' :=
  ⟨successorMaskInclusion H ha lad tw ra hg hg' mask mask' cover,
   successorMaskPreserves H ha lad tw ra hg hg' mask mask' cover'⟩

end IU4102.Native
