import IU4102AllParentMasks
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def AddressIndex (a L i l n : V) : Prop := l ∈ a ∧ rel L l n i

def addressIndexF (a L i l n : Nat) : F := both (.mem l a) (relF L l n i)

theorem addressIndexS (s : Nat → V) (a L i l n : Nat) :
    sat (addressIndexF a L i l n) s ↔ AddressIndex (s a) (s L) (s i) (s l) (s n) := by
  simp only [addressIndexF,AddressIndex,andS,sat,relS]

def SuccessorMaskAt (w a L W S i D : V) : Prop :=
  (∃ l n b M, AddressIndex a L i l n ∧ val W i b ∧ val S i M ∧ ChildMaskGraph w b M n D) ∨
    ((¬ ∃ l n, AddressIndex a L i l n) ∧ val S i D)

def successorMaskAtF (w a L W S i D : Nat) : F :=
  alt (ex <| ex <| ex <| ex <| both (addressIndexF (a+4) (L+4) (i+4) 3 2) <|
    both (valF (W+4) (i+4) 1) <| both (valF (S+4) (i+4) 0) (childMaskGraphF (w+4) 1 0 2 (D+4)))
    (both (.imp (ex (ex (addressIndexF (a+2) (L+2) (i+2) 1 0))) .bot) (valF S i D))

theorem successorMaskAtS (s : Nat → V) (w a L W S i D : Nat) :
    sat (successorMaskAtF w a L W S i D) s ↔
      SuccessorMaskAt (s w) (s a) (s L) (s W) (s S) (s i) (s D) := by
  simp only [successorMaskAtF,SuccessorMaskAt,orS,andS,exS,addressIndexS,childMaskGraphS,valS,sat,push,Not]

theorem successorMaskAtTotal (H : ZF V) {w a L W S i : V}
    (hw : omega w) (lad : ladder w a L) (space : SpacedLadders w a L) (bank : PhysicalWordBijections w a L W)
    (gS : fam S (fun j => j ∈ a ∧ ∃ r, succ r j))
    (typeS : ∀ j M, val S j M → graph M (el w) (fun U => sub U w))
    (ia : i ∈ a) (si : ∃ j, succ j i) :
    ∃ D, ∀ T, SuccessorMaskAt w a L W S i T ↔ T = D := by
  obtain ⟨M,iM⟩ := total gS (x := i) ⟨ia,si⟩
  by_cases adr : ∃ l n, AddressIndex a L i l n
  · obtain ⟨l,n,la,ni⟩ := adr
    have nitness := ni
    obtain ⟨T,lT,_⟩ := nitness
    have lw : lim l := (typed lad.1 lT).1.2
    obtain ⟨ell,_,se⟩ := hw.1.2 n ((space.omegaSlots l la lw n).mp ⟨i,ni⟩)
    obtain ⟨b,ib,gb,bo,bi⟩ := bank.slots l n i ell la ni se
    obtain ⟨D,mask⟩ := actualChildMaskGraph H se gb bo bi (typeS i M iM)
    refine ⟨D,fun T => ⟨?_,fun e => .inl ⟨l,n,b,M,⟨la,ni⟩,ib,iM,e.symm ▸ mask⟩⟩⟩
    rintro (⟨l',n',b',M',⟨la',ni'⟩,ib',iM',m'⟩|⟨none,_⟩)
    · obtain ⟨_,en⟩ := space.noOverlap l' l n' n i la' la ni' ni
      have eb := bank.distinct i b' b ib' ib
      have em := unique gS iM' iM
      subst n'; subst b'; subst M'
      exact graphValUnique H m'.1 mask.1 fun k U => (m'.2 k U).trans (mask.2 k U).symm
    · exact (none ⟨l,n,la,ni⟩).elim
  · refine ⟨M,fun T => ⟨?_,fun e => .inr ⟨adr,e.symm ▸ iM⟩⟩⟩
    rintro (⟨l,n,_,_,t,_,_,_⟩|⟨_,iT⟩)
    · exact (adr ⟨l,n,t⟩).elim
    · exact unique gS iT iM

/-- Assemble one actual raw successor payload across the whole spaced
tower. Unaddressed ranks leave the logical mask bank unchanged;
addressed ranks read the last digit and distribute every mask
under every physical parent. -/
theorem actualSuccessorMaskBank (H : ZF V) {w a L W S : V}
    (hw : omega w) (lad : ladder w a L) (space : SpacedLadders w a L) (bank : PhysicalWordBijections w a L W)
    (gS : fam S (fun j => j ∈ a ∧ ∃ r, succ r j))
    (typeS : ∀ j M, val S j M → graph M (el w) (fun U => sub U w)) :
    ∃ D, fam D (fun j => j ∈ a ∧ ∃ r, succ r j) ∧
      (∀ i M, val D i M → graph M (el w) (fun U => sub U w)) ∧
      ∀ i M, val D i M ↔ (i ∈ a ∧ ∃ j, succ j i) ∧ SuccessorMaskAt w a L W S i M := by
  obtain ⟨J,hJ⟩ := sep H a (fun i => ∃ r, succ r i) (ex (succF 0 1)) (fun _ => a)
    (by intros; simp only [exS,succS,push])
  obtain ⟨D,gD,eD⟩ := makeGraph H ⟨J,hJ⟩ (SuccessorMaskAt w a L W S)
    (ex (both (pairF 1 2 0) (successorMaskAtF 3 4 5 6 7 2 0)))
    (push w (push a (push L (push W fun _ => S))))
    (by intros; simp only [exS,andS,pairS,successorMaskAtS,push])
    (fun _ _ _ _ => trivial) (by
      rintro i ⟨ia,si⟩
      exact successorMaskAtTotal H hw lad space bank gS typeS ia si)
  exact ⟨D,gD,(fun i M m => ((eD i M).mp m).2.elim
    (fun ⟨_,_,_,_,_,_,_,c⟩ => c.1) (fun ⟨_,v⟩ => typeS i M v)),eD⟩

end IU4102.Native
