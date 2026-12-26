import IU4102WordBijections
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def AddressLength (w a L i ell : V) : Prop :=
  ∃ l n, l ∈ a ∧ n ∈ w ∧ rel L l n i ∧ succ n ell

def addressLengthF (w a L i ell : Nat) : F :=
  ex (ex (both (.mem 1 (a+2)) <| both (.mem 0 (w+2)) <|
    both (relF (L+2) 1 0 (i+2)) (succF 0 (ell+2))))

theorem addressLengthS (s : Nat → V) (w a L i ell : Nat) :
    sat (addressLengthF w a L i ell) s ↔ AddressLength (s w) (s a) (s L) (s i) (s ell) := by
  simp only [addressLengthF,AddressLength,exS,andS,sat,relS,succS,push]

def AddressWordReader (w a L J i f : V) : Prop :=
  ∃ ell, AddressLength w a L i ell ∧ CanonicalWordSlots w J ell f

def addressWordReaderF (w a L J i f : Nat) : F :=
  ex (both (addressLengthF (w+1) (a+1) (L+1) (i+1) 0)
    (canonicalWordSlotsF (w+1) (J+1) 0 (f+1)))

theorem addressWordReaderS (s : Nat → V) (w a L J i f : Nat) :
    sat (addressWordReaderF w a L J i f) s ↔ AddressWordReader (s w) (s a) (s L) (s J) (s i) (s f) := by
  simp only [addressWordReaderF,AddressWordReader,exS,andS,addressLengthS,canonicalWordSlotsS,push]

theorem addressLengthUnique (H : ZF V) {w a L i ell ell' : V} (space : SpacedLadders w a L)
    (e : AddressLength w a L i ell) (e' : AddressLength w a L i ell') : ell = ell' := by
  obtain ⟨l,n,la,_,i',s⟩ := e
  obtain ⟨l',n',la',_,i'',s'⟩ := e'
  have nn := (space.noOverlap l l' n n' i la la' i' i'').2
  subst n'
  exact succEq H s s'

theorem addressLengthTyped (H : ZF V) {w a L i ell : V} (hw : omega w)
    (e : AddressLength w a L i ell) : ell ∈ w ∧ ¬ void ell := by
  obtain ⟨_,n,_,nw,_,s⟩ := e
  obtain ⟨k,kw,sk⟩ := hw.1.2 n nw
  exact ⟨(succEq H sk s) ▸ kw,fun z => z n ((s n).mpr (.inr rfl))⟩

/-- Every positive finite physical depth has a canonical in-model slot
bijection. Replacement collects them only on the genuine address levels;
a common history index is fixed once before the construction. -/
theorem actualPhysicalWordBank (H : ZF V) {w a L : V} (hw : omega w) (ad : AD w)
    (ha : ord a) (lad : ladder w a L) (space : SpacedLadders w a L) :
    ∃ W, PhysicalWordBijections w a L W := by
  obtain ⟨J,j,ij⟩ := historyIndex H hw ad
  let dom := fun i : V => i ∈ a ∧ ∃ ell, AddressLength w a L i ell
  obtain ⟨D,eD⟩ := sep H a (fun i => ∃ ell, AddressLength w a L i ell)
    (ex (addressLengthF 2 3 4 1 0)) (push w (push a fun _ => L))
    (by intro; simp only [exS,addressLengthS,push])
  obtain ⟨W,hW,eW⟩ := makeGraph (A := dom) (B := fun _ => True) H
    ⟨D,eD⟩ (AddressWordReader w a L J)
    (ex (both (pairF 1 2 0) (addressWordReaderF 3 4 5 6 2 0)))
    (push w (push a (push L fun _ => J))) (by intros; simp only [exS,andS,pairS,addressWordReaderS,push])
    (fun _ _ _ _ => trivial) (by
      rintro i ⟨_,ell,e⟩
      obtain ⟨lw,pos⟩ := addressLengthTyped H hw e
      obtain ⟨f,_,_,_,ef⟩ := canonicalWordSlotsExists H lw pos j ij
      refine ⟨f,fun g => ⟨?_,fun h => ⟨ell,e,(ef g).mpr h⟩⟩⟩
      rintro ⟨k,ek,hg⟩
      have eq := addressLengthUnique H space ek e
      subst k
      exact (ef g).mp hg)
  refine ⟨W,⟨fun _ _ _ e e' => unique hW e e',?_⟩⟩
  intro l n i ell la ni ne
  have li : lim l := by
    obtain ⟨g,lg,_⟩ := ni
    exact (typed lad.1 lg).1.2
  have nw := (space.omegaSlots l la li n).mp ⟨i,ni⟩
  have e : AddressLength w a L i ell := ⟨l,n,la,nw,ni,ne⟩
  have ia := ha.1 l la i (ladderRankBelow lad ni)
  obtain ⟨f,if'⟩ := total hW (x := i) ⟨ia,ell,e⟩
  obtain ⟨_,k,ek,cf⟩ := (eW i f).mp if'
  have e' := addressLengthUnique H space ek e
  subst k
  obtain ⟨lw,pos⟩ := addressLengthTyped H hw e
  obtain ⟨g',hg,ig',og,eg⟩ := canonicalWordSlotsExists H lw pos j ij
  have fg := (eg f).mp cf
  subst g'
  exact ⟨f,if',hg,og,ig'⟩

/-- All physical address coordinates and the raw quotient are now
constructed from the genuine spaced ladder. In particular no extra
parent data or word/value rosters are externally chosen. -/
theorem actualRawQuotientFromSpacedLadders (H : ZF V) {w a L C E Q : V} (hw : omega w)
    (ad : AD w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (space : SpacedLadders w a L) :
    ∃ W P X R Y p, PhysicalWordBijections w a L W ∧ RawAddressLayout w a L W P ∧
      (∀ D, D ∈ X ↔ RawAddressData w a D) ∧ fam R (el a) ∧ graph p (el X) (el Y) ∧
      onto p (el Y) ∧ ∀ z, z ∈ Y ↔ cls (el X) (meet R a) z := by
  obtain ⟨W,hW⟩ := actualPhysicalWordBank H hw ad ha lad space
  obtain ⟨P,X,R,Y,p,lay,hX,hR,hp,sp,eY⟩ := actualRawQuotientFromSpacedWords H hw ha lad tw space hW
  exact ⟨W,P,X,R,Y,p,hW,lay,hX,hR,hp,sp,eY⟩

end IU4102.Native
