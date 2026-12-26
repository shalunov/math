import IU4102SuccessorMask
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def SourceAt (X I r k x : V) : Prop :=
  ∃ p, p ∈ X ∧ pair p r x ∧ val I p k

def sourceAtF (X I r k x : Nat) : F :=
  ex (both (.mem 0 (X+1)) (both (pairF 0 (r+1) (x+1)) (valF (I+1) 0 (k+1))))

theorem sourceAtS (s : Nat → V) (X I r k x : Nat) :
    sat (sourceAtF X I r k x) s ↔ SourceAt (s X) (s I) (s r) (s k) (s x) := by
  simp only [sourceAtF,SourceAt,exS,andS,sat,pairS,valS,push]

/-- Default is at slot zero, and also fills all unused source slots.
All other occupied slots are the actual successor of the injective
finite-walk index of the corresponding literal descendant. -/
def AlphabetSlot (X I r d n x : V) : Prop :=
  (void n ∧ x = d) ∨ ∃ k, succ k n ∧
    (SourceAt X I r k x ∨ ((¬ ∃ y, SourceAt X I r k y) ∧ x = d))

def alphabetSlotF (X I r d n x : Nat) : F :=
  alt (both (voidF n) (.eq x d)) <| ex (both (succF 0 (n+1)) <|
    alt (sourceAtF (X+1) (I+1) (r+1) 0 (x+1))
      (both (.imp (ex (sourceAtF (X+2) (I+2) (r+2) 1 0)) .bot) (.eq (x+1) (d+1))))

theorem alphabetSlotS (s : Nat → V) (X I r d n x : Nat) :
    sat (alphabetSlotF X I r d n x) s ↔ AlphabetSlot (s X) (s I) (s r) (s d) (s n) (s x) := by
  simp only [alphabetSlotF,AlphabetSlot,orS,andS,exS,voidS,succS,sourceAtS,sat,push,Not]

theorem alphabetSlotTotal (H : ZF V) {w X I r d n : V} (hw : omega w) (nw : n ∈ w)
    (inj : ∀ p q k, val I p k → val I q k → p = q) :
    ∃ x, ∀ y, AlphabetSlot X I r d n y ↔ y = x := by
  rcases natCases H hw n nw with vn|⟨k,_,sk⟩
  · refine ⟨d,fun y => ⟨?_,fun e => .inl ⟨vn,e⟩⟩⟩
    rintro (⟨_,e⟩|⟨k',s',_⟩)
    · exact e
    · exact (vn k' ((s' k').mpr (.inr rfl))).elim
  · by_cases fresh : ∃ x, SourceAt X I r k x
    · obtain ⟨x,p,pX,px,ip⟩ := fresh
      refine ⟨x,fun y => ⟨?_,fun e => .inr ⟨k,sk,.inl ⟨p,pX,e.symm ▸ px,ip⟩⟩⟩⟩
      rintro (⟨v,_⟩|⟨k',s',⟨q,_,qy,iq⟩|⟨no,_⟩⟩)
      · exact (v k ((sk k).mpr (.inr rfl))).elim
      · have e := succUniq H s' sk
        subst k'
        have e := inj q p k iq ip
        subst q
        exact (pairInj qy px).2
      · have e := succUniq H s' sk
        subst k'
        exact (no ⟨x,p,pX,px,ip⟩).elim
    · refine ⟨d,fun y => ⟨?_,fun e => .inr ⟨k,sk,.inr ⟨fresh,e⟩⟩⟩⟩
      rintro (⟨v,_⟩|⟨k',s',r'|⟨_,e⟩⟩)
      · exact (v k ((sk k).mpr (.inr rfl))).elim
      · have e := succUniq H s' sk
        subst k'
        exact (fresh ⟨y,r'⟩).elim
      · exact e

theorem alphabetSlotTyped {C X I r d n x : V} (cd : row C r d)
    (ty : ∀ p x, p ∈ X → pair p r x → row C r x)
    (s : AlphabetSlot X I r d n x) : row C r x := by
  rcases s with ⟨_,e⟩|⟨_,_,⟨p,h,g,_⟩|⟨_,e⟩⟩
  · exact e.symm ▸ cd
  · exact ty p x h g
  · exact e.symm ▸ cd

def AlphabetRoster (w X I r d F' : V) : Prop :=
  ∀ n x, val F' n x ↔ n ∈ w ∧ AlphabetSlot X I r d n x

def alphabetRosterF (w X I r d F' : Nat) : F :=
  .all (.all (iffF (valF (F'+2) 1 0)
    (both (.mem 1 (w+2)) (alphabetSlotF (X+2) (I+2) (r+2) (d+2) 1 0))))

theorem alphabetRosterS (s : Nat → V) (w X I r d F' : Nat) :
    sat (alphabetRosterF w X I r d F') s ↔ AlphabetRoster (s w) (s X) (s I) (s r) (s d) (s F') := by
  simp only [alphabetRosterF,AlphabetRoster,sat,iffS,valS,andS,alphabetSlotS,push]

theorem actualAlphabetRoster (H : ZF V) {w C X I r d : V} (hw : omega w) (cd : row C r d)
    (ty : ∀ p x, p ∈ X → pair p r x → row C r x)
    (inj : ∀ p q k, val I p k → val I q k → p = q) :
    ∃ F', RankedRoster w C r F' ∧ AlphabetRoster w X I r d F' := by
  exact makeGraph H ⟨w,fun _ => Iff.rfl⟩ (AlphabetSlot X I r d)
    (ex (both (pairF 1 2 0) (alphabetSlotF 3 4 5 6 2 0)))
    (push X (push I (push r fun _ => d))) (by intros; simp only [exS,andS,pairS,alphabetSlotS,push])
    (fun _ _ _ s => alphabetSlotTyped cd ty s) (fun _ kw => alphabetSlotTotal H hw kw inj)

theorem seenAlphabetSlots {w X I r d f x : V} (hw : omega w) (g : graph I (el X) (el w))
    (F' : AlphabetRoster w X I r d f) :
    (∃ n, val f n x) ↔ x = d ∨ ∃ p, p ∈ X ∧ pair p r x := by
  constructor
  · rintro ⟨n,nx⟩
    rcases ((F' n x).mp nx).2 with ⟨_,e⟩|⟨_,_,⟨p,pX,px,_⟩|⟨_,e⟩⟩
    · exact .inl e
    · exact .inr ⟨p,pX,px⟩
    · exact .inl e
  · rintro (e|⟨p,pX,px⟩)
    · subst x
      obtain ⟨z,zw,vz⟩ := hw.1.1
      exact ⟨z,(F' z d).mpr ⟨zw,.inl ⟨vz,rfl⟩⟩⟩
    · obtain ⟨k,pk⟩ := total g pX
      obtain ⟨n,nw,sn⟩ := hw.1.2 k (typed g pk).2
      exact ⟨n,(F' n x).mpr ⟨nw,.inr ⟨k,sn,.inl ⟨p,pX,px,pk⟩⟩⟩⟩

end IU4102.Native
