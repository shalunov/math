import IU4102AddressRow
import IU4103Histories
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- At zero-based index n the actual address node is the word of
length n+1. The word is the prefix graph of the given path. -/
def PhysicalPrefix (w p n h : V) : Prop :=
  ∃ k, k ∈ w ∧ succ n k ∧ past p k h

def physicalPrefixF (w p n h : Nat) : F :=
  ex (both (.mem 0 (w+1)) (both (succF (n+1) 0) (pastF (p+1) 0 (h+1))))

theorem physicalPrefixS (s : Nat → V) (w p n h : Nat) :
    sat (physicalPrefixF w p n h) s ↔ PhysicalPrefix (s w) (s p) (s n) (s h) := by
  simp only [physicalPrefixF,PhysicalPrefix,exS,andS,sat,succS,pastS,push]

theorem physicalPrefixExists (H : ZF V) {w p n : V} (hw : omega w) (hn : n ∈ w) :
    ∃ h, ∀ u, PhysicalPrefix w p n u ↔ u = h := by
  obtain ⟨k,hk,s⟩ := hw.1.2 n hn
  obtain ⟨h,hp⟩ := pastExists H p k
  refine ⟨h,fun u => ⟨?_,fun e => ⟨k,hk,s,e.symm ▸ hp⟩⟩⟩
  rintro ⟨k',_,s',h'⟩
  have ek := succEq H s' s
  exact pastUnique H (ek ▸ h') hp

theorem physicalPrefixFamily (H : ZF V) {w : V} (hw : omega w) (p : V) :
    ∃ P, fam P (el w) ∧ ∀ n t, val P n t ↔ n ∈ w ∧ PhysicalPrefix w p n t := by
  exact makeGraph H ⟨w,fun _ => Iff.rfl⟩ (PhysicalPrefix w p)
    (ex (both (pairF 1 2 0) (physicalPrefixF 3 4 2 0)))
    (push w fun _ => p) (by intros; simp only [exS,andS,pairS,physicalPrefixS,push])
    (fun _ _ _ _ => trivial) (fun _ hn => physicalPrefixExists H hw hn)

/-- At an actual omega-scheduled limit, every prefix word is read
against its actual corresponding address-level roster. The bank
has physical finite words for its domain, not chosen representatives
of their values. -/
structure AddressNodeBank (w L C i A : V) : Prop where
  family : fam A (el w)
  nodes : ∀ n f j k, val A n f → rel L i n j → succ n k →
    graph f (fun word => maps word k w) (row C j)

def PathPick (P A n x : V) : Prop :=
  ∃ t f, val P n t ∧ val A n f ∧ val f t x

def pathPickF (P A n x : Nat) : F :=
  ex (ex (both (valF (P+2) (n+2) 1)
    (both (valF (A+2) (n+2) 0) (valF 0 1 (x+2)))))

theorem pathPickS (s : Nat → V) (P A n x : Nat) :
    sat (pathPickF P A n x) s ↔ PathPick (s P) (s A) (s n) (s x) := by
  simp only [pathPickF,PathPick,exS,andS,valS,push]

theorem pathCodes (H : ZF V) {w L C i A p : V}
    (hw : omega w) (gp : maps p w w) (b : AddressNodeBank w L C i A)
    (dw : ∀ n, LadderDomain L i n ↔ n ∈ w) :
    ∃ P f, (∀ n t, val P n t ↔ n ∈ w ∧ PhysicalPrefix w p n t) ∧
      LimitCode L C i f ∧ ∀ n x, val f n x ↔ n ∈ w ∧ PathPick P A n x := by
  obtain ⟨P,hP,eP⟩ := physicalPrefixFamily H hw p
  obtain ⟨f,hf,ef⟩ := makeGraph (A := el w) (B := fun _ => True)
    H ⟨w,fun _ => Iff.rfl⟩ (PathPick P A)
    (ex (both (pairF 1 2 0) (pathPickF 3 4 2 0))) (push P fun _ => A)
    (by intros; simp only [exS,andS,pairS,pathPickS,push])
    (fun _ _ _ _ => trivial) (by
      intro n hn
      obtain ⟨t,ht⟩ := total hP hn
      obtain ⟨k,hk,sk,pk⟩ := ((eP n t).mp ht).2
      obtain ⟨a,ha⟩ := total b.family hn
      obtain ⟨j,hj⟩ := (dw n).mpr hn
      have ga := b.nodes n a j k ha hj sk
      have gt := pastMaps gp ((omegaOrd H hw).1 k hk) pk
      obtain ⟨x,hx⟩ := total ga gt
      refine ⟨x,fun y => ⟨?_,fun e => ⟨t,a,ht,ha,e.symm ▸ hx⟩⟩⟩
      rintro ⟨u,c,hu,hc,uy⟩
      have e := unique hP hu ht
      have e' := unique b.family hc ha
      subst u
      subst c
      exact unique ga uy hx)
  have td : LadderDomain L i = el w := funext fun n => propext (dw n)
  refine ⟨P,f,eP,⟨td.symm ▸ hf,?_⟩,ef⟩
  intro n j x nj nx
  obtain ⟨_,t,a,nt,na,tx⟩ := (ef n x).mp nx
  obtain ⟨k,_,sk,_⟩ := ((eP n t).mp nt).2
  exact (typed (b.nodes n a j k na nj sk) tx).2

/-- Literal evaluation of a full path through the addressed rosters,
then formation of the dependent value graph in the same model. -/
theorem addressedPathValue (H : ZF V) {w a L C E Q i A p : V}
    (hw : omega w) (oa : ord a) (t : tower w a L C E Q)
    (lad : ladder w a L) (ia : le i a) (limi : lim i) (gp : maps p w w)
    (b : AddressNodeBank w L C i A) (dw : ∀ n, LadderDomain L i n ↔ n ∈ w) :
    ∃ F P f g, fam F (fun j => le j a) ∧
      (∀ j r, val F j r ↔ le j a ∧ RankReader C E j r) ∧
      (∀ n z, val P n z ↔ n ∈ w ∧ PhysicalPrefix w p n z) ∧
      row C i f ∧
      (∀ n x, val f n x ↔ n ∈ w ∧ PathPick P A n x) ∧ LimitValueGraph L F i f g := by
  obtain ⟨P,f,hP,cf,ef⟩ := pathCodes H hw gp b dw
  obtain ⟨F,fF,rF⟩ := rankReaderFamily H t
  obtain ⟨g,eg⟩ := limitValueExists H oa ia lad fF rF (fun _ j => rowSet t.1 j) cf
  exact ⟨F,P,f,g,fF,rF,hP,(limitDiagramRow t ia limi f).mpr cf,ef,(eg g).mpr rfl⟩

end IU4102.Native
