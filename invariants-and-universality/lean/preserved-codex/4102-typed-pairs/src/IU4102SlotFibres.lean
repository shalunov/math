import IU4102PrefixCompatibility
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}

def Siblings (w a L W i k l : V) : Prop :=
  ∀ r m, PhysicalParent w a L W i k r m ↔ PhysicalParent w a L W i l r m

def siblingsF (w a L W i k l : Nat) : F :=
  .all (.all (iffF (physicalParentF (w+2) (a+2) (L+2) (W+2) (i+2) (k+2) 1 0)
    (physicalParentF (w+2) (a+2) (L+2) (W+2) (i+2) (l+2) 1 0)))

theorem siblingsS (s : Nat → V) (w a L W i k l : Nat) :
    sat (siblingsF w a L W i k l) s ↔
      Siblings (s w) (s a) (s L) (s W) (s i) (s k) (s l) := by
  simp only [siblingsF,Siblings,sat,iffS,physicalParentS,push]

theorem Siblings.refl : Siblings w a L W i k k := fun _ _ => Iff.rfl

theorem Siblings.symm (h : Siblings w a L W i k l) : Siblings w a L W i l k :=
  fun r m => (h r m).symm

theorem Siblings.trans (h : Siblings w a L W i k l) (g : Siblings w a L W i l t) :
    Siblings w a L W i k t := fun r m => (h r m).trans (g r m)

variable (trees : AddressTrees w a L W)
include trees

theorem AddressTrees.siblings (H : ZF V)
    (km : PhysicalParent w a L W i k r m) (lm : PhysicalParent w a L W i l r m) :
    Siblings w a L W i k l := by
  have one (x y : V) (xm : PhysicalParent w a L W i x r m) (ym : PhysicalParent w a L W i y r m)
      (b n : V) (xn : PhysicalParent w a L W i x b n) : PhysicalParent w a L W i y b n := by
    obtain ⟨er,em⟩ := physicalParentUnique H trees.nats trees.ladders trees.spaced trees.words xm xn
    subst b; subst n
    exact ym
  exact fun b n => ⟨one k l km lm b n,one l k lm km b n⟩

theorem AddressTrees.child (H : ZF V) (stem : ParentStem w a L i r n j)
    (mw : m ∈ w) (dw : d ∈ w) :
    ∃ k, k ∈ w ∧ PhysicalParent w a L W i k r m ∧ FreeSlot a L W i k d := by
  obtain ⟨l,la,nw,jw,jn,ni,jr⟩ := stem
  obtain ⟨b,_,nb⟩ := trees.nats.1.2 n nw
  obtain ⟨e,ie,ge,_⟩ := trees.words.slots l n i b la ni nb
  obtain ⟨g,rg,gg,og,_⟩ := trees.words.slots l j r n la jr jn
  obtain ⟨t,tm⟩ := og m mw
  obtain ⟨s,ap⟩ := appendExists H t n d
  have gt := (typed gg tm).1
  obtain ⟨k,sk⟩ := total ge (appendMaps H gt nb dw ap)
  exact ⟨k,(typed ge sk).2,
    ⟨n,j,s,t,e,g,⟨l,la,nw,jw,jn,ni,jr⟩,ie,sk,appendIsPast H gt ap,rg,tm⟩,
    .inr ⟨l,n,e,s,⟨la,ni⟩,ie,sk,(appendRead H ap).mpr (.inr ⟨rfl,rfl⟩)⟩⟩

theorem AddressTrees.fibreOnto (H : ZF V) (kw : k ∈ w) (dw : d ∈ w) :
    ∃ l, l ∈ w ∧ Siblings w a L W i k l ∧ FreeSlot a L W i l d := by
  by_cases par : ∃ r m, PhysicalParent w a L W i k r m
  · obtain ⟨r,m,km⟩ := par
    have edge := km
    obtain ⟨n,j,_,_,_,g,stem,_,_,_,rg,tm⟩ := edge
    obtain ⟨_,la,_,_,jn,_,jr⟩ := show ParentStem w a L i r n j from stem
    have mw := (typed (trees.decode la jr jn rg).1 tm).2
    obtain ⟨l,lw,lm,ld⟩ := trees.child H stem mw dw
    exact ⟨l,lw,trees.siblings H km lm,ld⟩
  obtain ⟨l,lw,ld⟩ := freeSlotSurjective (i := i) H trees.nats trees.ladders trees.spaced trees.words dw
  refine ⟨l,lw,?_,ld⟩
  intro r m
  refine ⟨fun km => (par ⟨r,m,km⟩).elim,?_⟩
  rintro ⟨_,_,_,_,_,_,⟨_,la,nw,jw,jn,ni,jr⟩,_⟩
  obtain ⟨t,kt⟩ := physicalParentAtChild H trees.nats trees.words la nw jw jn ni jr kw
  exact (par ⟨r,t,kt⟩).elim


end IU4102.Native
