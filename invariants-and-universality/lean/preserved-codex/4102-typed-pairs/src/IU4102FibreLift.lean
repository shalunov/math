import IU4102RichDigits
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}

def AtDigit (w a L W i k d l : V) : Prop :=
  l ∈ w ∧ Siblings w a L W i k l ∧ FreeSlot a L W i l d

def atDigitF (w a L W i k d l : Nat) : F :=
  both (.mem l w) (both (siblingsF w a L W i k l) (freeSlotF a L W i l d))

theorem atDigitS (s : Nat → V) (w a L W i k d l : Nat) :
    sat (atDigitF w a L W i k d l) s ↔
      AtDigit (s w) (s a) (s L) (s W) (s i) (s k) (s d) (s l) := by
  simp only [atDigitF,AtDigit,sat,andS,siblingsS,freeSlotS]

def AtMappedDigit (w a L W i f k l : V) : Prop :=
  ∃ d e, FreeSlot a L W i k d ∧ val f d e ∧ AtDigit w a L W i k e l

def atMappedDigitF (w a L W i f k l : Nat) : F :=
  ex (ex (both (freeSlotF (a+2) (L+2) (W+2) (i+2) (k+2) 1)
    (both (valF (f+2) 1 0) (atDigitF (w+2) (a+2) (L+2) (W+2) (i+2) (k+2) 0 (l+2)))))

theorem atMappedDigitS (s : Nat → V) (w a L W i f k l : Nat) :
    sat (atMappedDigitF w a L W i f k l) s ↔
      AtMappedDigit (s w) (s a) (s L) (s W) (s i) (s f) (s k) (s l) := by
  simp only [atMappedDigitF,AtMappedDigit,exS,andS,freeSlotS,valS,atDigitS,push]

structure FibreLift (w a L W i f g : V) : Prop where
  source : maps f w w
  slots : maps g w w
  read : ∀ k l, val g k l ↔ k ∈ w ∧ AtMappedDigit w a L W i f k l

theorem FibreLift.together (lift' : FibreLift w a L W i f g) (kl : val g k l) :
    Siblings w a L W i k l := by
  obtain ⟨_,_,_,_,_,_,siblings,_⟩ := (lift'.read k l).mp kl
  exact siblings

variable (trees : AddressTrees w a L W)
include trees

theorem AddressTrees.digit (kw : k ∈ w) :
    ∃ d, d ∈ w ∧ FreeSlot a L W i k d := by
  obtain ⟨d,kd⟩ := freeSlotTotal (i := i) trees.nats trees.ladders trees.spaced trees.words kw
  exact ⟨d,freeSlotWord trees.nats trees.ladders trees.spaced trees.words kw kd,kd⟩

theorem AddressTrees.digitEq (kd : FreeSlot a L W i k d) (ke : FreeSlot a L W i k e) : d = e :=
  freeSlotUnique trees.nats trees.ladders trees.spaced trees.words kd ke

theorem AddressTrees.atDigit (H : ZF V) (kw : k ∈ w) (dw : d ∈ w) :
    ∃ l, l ∈ w ∧ ∀ t, AtDigit w a L W i k d t ↔ t = l := by
  obtain ⟨l,lw,sib,ld⟩ := trees.fibreOnto (i := i) H kw dw
  exact ⟨l,lw,fun t => ⟨fun h => trees.fibreUnique H (h.2.1.symm.trans sib) h.2.2 ld,
    fun e => e.symm ▸ (show AtDigit w a L W i k d l from ⟨lw,sib,ld⟩)⟩⟩

theorem AddressTrees.lift (H : ZF V) (i : V) (gf : maps f w w) :
    ∃ g, FibreLift w a L W i f g := by
  obtain ⟨g,gg,read⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
    (AtMappedDigit w a L W i f) (atMappedDigitF 2 3 4 5 6 7 1 0)
    (push w (push a (push L (push W (push i (fun _ => f)))))) (by intros; simp only [atMappedDigitS,push])
    (by
      intro k kw
      obtain ⟨d,dw,kd⟩ := trees.digit (i := i) kw
      obtain ⟨e,de⟩ := total gf dw
      obtain ⟨l,lw,eq⟩ := trees.atDigit (i := i) H kw (typed gf de).2
      refine ⟨l,lw,fun t => ⟨?_,fun et => ⟨d,e,kd,de,(eq t).mpr et⟩⟩⟩
      rintro ⟨d',e',kd',de',at'⟩
      have ed := trees.digitEq kd' kd
      subst d'
      have ee := unique gf de' de
      subst e'
      exact (eq t).mp at')
  exact ⟨g,gf,gg,read⟩

theorem AddressTrees.liftRead (lift' : FibreLift w a L W i f g) (kw : k ∈ w)
    (kd : FreeSlot a L W i k d) (le' : FreeSlot a L W i l e) (lw : l ∈ w)
    (sib : Siblings w a L W i k l) : val g k l ↔ val f d e := by
  refine ⟨?_,fun de => (lift'.read k l).mpr ⟨kw,d,e,kd,de,lw,sib,le'⟩⟩
  intro kl
  obtain ⟨_,d',e',kd',de',_,_,le''⟩ := (lift'.read k l).mp kl
  exact (trees.digitEq kd' kd) ▸ (trees.digitEq le'' le') ▸ de'

theorem AddressTrees.liftInj (H : ZF V) (lift' : FibreLift w a L W i f g) (if' : inj f) :
    inj g := by
  intro k m l kl ml
  obtain ⟨_,d,e,kd,de,_,s,le'⟩ := (lift'.read k l).mp kl
  obtain ⟨_,p,q,mp,pq,_,t,lq⟩ := (lift'.read m l).mp ml
  have eq := trees.digitEq le' lq
  subst q
  have dp := if' d p e de pq
  subst p
  exact trees.fibreUnique H (s.trans t.symm) kd mp


end IU4102.Native
