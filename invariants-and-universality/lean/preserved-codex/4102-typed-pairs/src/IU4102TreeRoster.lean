import IU4102TreeCell
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}

def TypedRoster (w i f : V) : Prop := graph f (el w) (CellShape w i)

theorem RawAddressData.roster (raw : RawAddressData w a D) (di : val D i f) :
    TypedRoster w i f := by
  have shape {k x : V} (kx : val f k x) : CellShape w i x :=
    ⟨fun zi => (typed (raw.base i f di zi) kx).2,
      fun j ji => (typed (raw.successor i j f di ji) kx).2,
      fun li => (typed (raw.limit i f di li) kx).2⟩
  by_cases zi : void i
  · exact retype (raw.base i f di zi) fun _ _ kx => shape kx
  by_cases si : ∃ j, succ j i
  · obtain ⟨j,ji⟩ := si
    exact retype (raw.successor i j f di ji) fun _ _ kx => shape kx
  · exact retype (raw.limit i f di ⟨zi,si⟩) fun _ _ kx => shape kx

def MovedEntry (w L W U i f l y : V) : Prop :=
  ∃ k x, rel U i k l ∧ val f k x ∧ MovedCell w L W U i x y

def movedEntryF (w L W U i f l y : Nat) : F :=
  ex (ex (both (relF (U+2) (i+2) 1 (l+2)) (both (valF (f+2) 1 0)
    (movedCellF (w+2) (L+2) (W+2) (U+2) (i+2) 0 (y+2)))))

theorem movedEntryS (s : Nat → V) (w L W U i f l y : Nat) :
    sat (movedEntryF w L W U i f l y) s ↔
      MovedEntry (s w) (s L) (s W) (s U) (s i) (s f) (s l) (s y) := by
  simp only [movedEntryF,MovedEntry,exS,andS,relS,valS,movedCellS,push]

def MovedRoster (w L W U i f g : V) : Prop :=
  fam g (el w) ∧ ∀ l y, val g l y ↔ l ∈ w ∧ MovedEntry w L W U i f l y

def movedRosterF (w L W U i f g : Nat) : F :=
  both (rankFamF w g) (.all (.all (iffF (valF (g+2) 1 0)
    (both (.mem 1 (w+2)) (movedEntryF (w+2) (L+2) (W+2) (U+2) (i+2) (f+2) 1 0)))))

theorem movedRosterS (s : Nat → V) (w L W U i f g : Nat) :
    sat (movedRosterF w L W U i f g) s ↔
      MovedRoster (s w) (s L) (s W) (s U) (s i) (s f) (s g) := by
  simp only [movedRosterF,MovedRoster,andS,rankFamS,sat,iffS,valS,movedEntryS,push]

theorem TreeAction.roster (H : ZF V) (per : TreeAction w a L W U)
    (trees : AddressTrees w a L W) (ia : i ∈ a) (gf : TypedRoster w i f) :
    ∃ g, TypedRoster w i g ∧ ∀ t, MovedRoster w L W U i f t ↔ t = g := by
  obtain ⟨g,gg,eg⟩ := codedGraph (A := el w) (T := CellShape w i) H ⟨w,fun _ => Iff.rfl⟩
    (MovedEntry w L W U i f) (movedEntryF 2 3 4 5 6 7 1 0)
    (push w (push L (push W (push U (push i (fun _ => f)))))) (by intros; simp only [movedEntryS,push])
    (by
      intro l lw
      obtain ⟨k,kl⟩ := per.ontoAt ia lw
      obtain ⟨x,kx⟩ := total gf (per.types kl).2.1
      obtain ⟨y,gy,ey⟩ := per.cell H trees ia (typed gf kx).2
      refine ⟨y,gy,fun v => ⟨?_,fun e => ⟨k,x,kl,kx,(ey v).mpr e⟩⟩⟩
      rintro ⟨k',x',kl',kx',mv⟩
      have ek := per.distinct kl' kl
      subst k'
      have ex := unique gf kx' kx
      subst x'
      exact (ey v).mp mv)
  have ok : MovedRoster w L W U i f g := ⟨graphWiden gg (fun _ _ => trivial),eg⟩
  exact ⟨g,gg,fun t => ⟨fun h => graphValUnique H h.1 gg fun l y =>
    (h.2 l y).trans (eg l y).symm,fun e => e.symm ▸ ok⟩⟩

theorem MovedRoster.entry (per : SlotBank w a U) (gf : TypedRoster w i f)
    (move : MovedRoster w L W U i f g) (kl : rel U i k l) (kx : val f k x) (ly : val g l y) :
    MovedCell w L W U i x y := by
  obtain ⟨_,m,u,ml,mu,cell⟩ := (move.2 l y).mp ly
  have em := per.distinct ml kl
  subst m
  have eu := unique gf mu kx
  subst u
  exact cell

theorem TreeAction.rosterReverse (H : ZF V) (per : TreeAction w a L W U)
    (inv : TreeAction w a L W U') (rev : ∀ i l k, rel U' i l k ↔ rel U i k l)
    (trees : AddressTrees w a L W) (ia : i ∈ a) (gf : TypedRoster w i f)
    (move : MovedRoster w L W U i f g) : MovedRoster w L W U' i g f := by
  refine ⟨graphWiden gf (fun _ _ => trivial),?_⟩
  intro k x
  constructor
  · intro kx
    obtain ⟨kw,gx⟩ := typed gf kx
    obtain ⟨l,kl⟩ := per.defined ia kw
    obtain ⟨y,ly⟩ := total move.1 (per.types kl).2.2
    exact ⟨kw,l,y,(rev i l k).mpr kl,ly,per.cellReverse H inv rev trees ia gx
      (move.entry per.toSlotBank gf kl kx ly)⟩
  · rintro ⟨kw,l,y,lk,ly,cell⟩
    have kl := (rev i l k).mp lk
    obtain ⟨x',kx'⟩ := total gf kw
    obtain ⟨g',gg,eg⟩ := per.roster H trees ia gf
    have gg' : TypedRoster w i g := ((eg g).mp move).symm ▸ gg
    obtain ⟨v,_,ev⟩ := inv.cell H trees ia (typed gg' ly).2
    have mv := per.cellReverse H inv rev trees ia (typed gf kx').2
      (move.entry per.toSlotBank gf kl kx' ly)
    exact (((ev x').mp mv).trans ((ev x).mp cell).symm) ▸ kx'


end IU4102.Native
