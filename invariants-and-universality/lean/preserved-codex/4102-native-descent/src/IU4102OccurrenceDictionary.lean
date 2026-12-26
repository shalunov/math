import IU4102ActualRawBasic
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def OccursAt (E i g x n : V) : Prop :=
  ∃ y, val g n y ∧ rel E i x y

def occursAtF (E i g x n : Nat) : F :=
  ex (both (valF (g+1) (n+1) 0) (relF (E+1) (i+1) (x+1) 0))

theorem occursAtS (s : Nat → V) (E i g x n : Nat) :
    sat (occursAtF E i g x n) s ↔ OccursAt (s E) (s i) (s g) (s x) (s n) := by
  simp only [occursAtF,OccursAt,exS,andS,valS,relS,push]

def FirstOccurrence (w E i g x n : V) : Prop :=
  firstOn w (OccursAt E i g x) n

def firstOccurrenceF (w E i g x n : Nat) : F :=
  both (.mem n w) <| both (occursAtF E i g x n) <|
    .all (.imp (.mem 0 (n+1)) (.imp (occursAtF (E+1) (i+1) (g+1) (x+1) 0) .bot))

theorem firstOccurrenceS (s : Nat → V) (w E i g x n : Nat) :
    sat (firstOccurrenceF w E i g x n) s ↔ FirstOccurrence (s w) (s E) (s i) (s g) (s x) (s n) := by
  simp only [firstOccurrenceF,FirstOccurrence,firstOn,andS,sat,occursAtS,push,Not]

theorem firstOccurrenceExists (H : ZF V) {w C E i g x : V}
    (hw : omega w) (h : RankedRoster w C i g) (ex : ∃ n, OccursAt E i g x n) :
    ∃ n, ∀ m, FirstOccurrence w E i g x m ↔ m = n := by
  obtain ⟨n,f⟩ := firstExists H (omegaOrd H hw) (OccursAt E i g x)
    (occursAtF 1 2 3 4 0) (push E (push i (push g fun _ => x)))
    (by intro; simp only [occursAtS,push])
    (by obtain ⟨n,y,ny,e⟩ := ex; exact ⟨n,(typed h ny).1,y,ny,e⟩)
  exact ⟨n,fun m => ⟨fun e => firstUnique H (omegaOrd H hw) e f,fun e => e.symm ▸ f⟩⟩

theorem firstOccurrenceReflect (H : ZF V) {w a L C E Q i g x y n m : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ia : le i a) (h : RankedRoster w C i g)
    (fn : FirstOccurrence w E i g x n) (fm : FirstOccurrence w E i g y m) :
    n = m ↔ rel E i x y := by
  have e := towerEquiv H tw lad ha ia
  constructor
  · intro en
    subst m
    obtain ⟨u,nu,xu⟩ := fn.2.1
    obtain ⟨v,nv,yv⟩ := fm.2.1
    have ev := unique h nv nu
    subst v
    exact e.2.2 x u y xu (e.2.1 y u yv)
  · intro xy
    have iffAt (p : V) : OccursAt E i g x p ↔ OccursAt E i g y p :=
      ⟨fun ⟨d,pd,xd⟩ => ⟨d,pd,e.2.2 y x d (e.2.1 x y xy) xd⟩,
        fun ⟨d,pd,yd⟩ => ⟨d,pd,e.2.2 x y d xy yd⟩⟩
    have n' : FirstOccurrence w E i g y n :=
      ⟨fn.1,(iffAt n).mp fn.2.1,fun k kn h' => fn.2.2 k kn ((iffAt k).mpr h')⟩
    exact firstUnique H (omegaOrd H hw) n' fm

def OccurrenceDomain (C E J u p : V) : Prop :=
  ∃ i x g, i ∈ u ∧ row C i x ∧ pair p i x ∧ val J i g ∧ ∃ n, OccursAt E i g x n

def occurrenceDomainF (C E J u p : Nat) : F :=
  ex <| ex <| ex <| both (.mem 2 (u+3)) <| both (rowF (C+3) 2 1) <|
    both (pairF (p+3) 2 1) <| both (valF (J+3) 2 0) (ex (occursAtF (E+4) 3 1 2 0))

theorem occurrenceDomainS (s : Nat → V) (C E J u p : Nat) :
    sat (occurrenceDomainF C E J u p) s ↔ OccurrenceDomain (s C) (s E) (s J) (s u) (s p) := by
  simp only [occurrenceDomainF,OccurrenceDomain,exS,andS,sat,rowS,pairS,valS,occursAtS,push]

theorem occurrenceDomainSet (H : ZF V) (C E J u : V) :
    internal (OccurrenceDomain C E J u) := by
  obtain ⟨R,hR⟩ := rangeSetExists H C
  obtain ⟨B,hB⟩ := H.2.2.2.2.1 R
  obtain ⟨X,hX⟩ := pairBound H u B
  obtain ⟨A,hA⟩ := sep H X (OccurrenceDomain C E J u)
    (occurrenceDomainF 1 2 3 4 0) (push C (push E (push J fun _ => u)))
    (by intro; simp only [occurrenceDomainS,push])
  refine ⟨A,fun p => (hA p).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨i,x,_,iu,⟨D,id',xd⟩,p',_,_⟩
  exact hX i x p iu ((hB x).mpr ⟨D,(((hR R).mpr rfl) D).mpr ⟨i,id'⟩,xd⟩) p'

def DictionaryRead (w E J p n : V) : Prop :=
  ∃ i x g, pair p i x ∧ val J i g ∧ FirstOccurrence w E i g x n

def dictionaryReadF (w E J p n : Nat) : F :=
  ex <| ex <| ex <| both (pairF (p+3) 2 1) <| both (valF (J+3) 2 0)
    (firstOccurrenceF (w+3) (E+3) 2 0 1 (n+3))

theorem dictionaryReadS (s : Nat → V) (w E J p n : Nat) :
    sat (dictionaryReadF w E J p n) s ↔ DictionaryRead (s w) (s E) (s J) (s p) (s n) := by
  simp only [dictionaryReadF,DictionaryRead,exS,andS,pairS,valS,firstOccurrenceS,push]

/-- One actual internal dictionary for the whole fixed prefix. It reads
each encountered class by the first natural slot of the one fixed raw
representative. No family of representatives of its old values is used. -/
theorem occurrenceDictionary (H : ZF V) {w C E J u a : V} (hw : omega w)
    (hJ : fam J (el a)) (types : ∀ i g, val J i g → RankedRoster w C i g) :
    ∃ F', graph F' (OccurrenceDomain C E J u) (el w) ∧
      ∀ p n, val F' p n ↔ OccurrenceDomain C E J u p ∧ DictionaryRead w E J p n := by
  refine makeGraph H (occurrenceDomainSet H C E J u) (DictionaryRead w E J)
    (ex (both (pairF 1 2 0) (dictionaryReadF 3 4 5 2 0))) (push w (push E fun _ => J))
    (by intros; simp only [exS,andS,pairS,dictionaryReadS,push]) ?_ ?_
  · rintro p n _ ⟨_,_,_,_,_,h⟩
    exact h.1
  · rintro p ⟨i,x,g,_,_,p',ig,ex⟩
    obtain ⟨n,en⟩ := firstOccurrenceExists H hw (types i g ig) ex
    refine ⟨n,fun m => ⟨?_,fun h => ⟨i,x,g,p',ig,(en m).mpr h⟩⟩⟩
    rintro ⟨i',x',g',p'',ig',m'⟩
    obtain ⟨rfl,rfl⟩ := pairInj p'' p'
    have gg := unique hJ ig' ig
    subst g'
    exact (en m).mp m'

end IU4102.Native
