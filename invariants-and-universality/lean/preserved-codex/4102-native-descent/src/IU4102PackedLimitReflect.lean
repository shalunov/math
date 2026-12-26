import IU4102PackedLimitCodes
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

theorem packedKnownOutput (H : ZF V) {w a L C I K A M J k y i n t f r : V}
    (lad : ladder w a L) (ii : inj I) (ik : inj K) (hJ : fam J (el a))
    (em : ∀ p z, val M p z ↔ LiftRecord C a p ∧ UniformLift w L A p z)
    (kr : rel L a k r) (in' : val I i n) (nk : val K n k) (st : succ i t) (if' : val J i f)
    (d : PackedDigit L a I K A M J k y) : LiftOutput w L A t f r y := by
  obtain ⟨r',kr',hz|⟨i',n',t',f',p,in'',nk',st',if'',p',py⟩⟩ := d
  · exact (hz.1 ⟨i,n,in',nk⟩).elim
  · have e := ladderRankUnique lad kr' kr
    have e' := ik n' n k nk' nk
    subst r'; subst n'
    have e := ii i' i n in'' in'
    subst i'
    have e := succEq H st' st
    have e' := unique hJ if'' if'
    subst t'; subst f'
    exact (packedItemRead em p' py).2

theorem packedDefaultOutput {w a L I K A M J k y r : V}
    (lad : ladder w a L) (kr : rel L a k r) (off : ¬ OccupiedSlot I K k)
    (d : PackedDigit L a I K A M J k y) : val A r y := by
  obtain ⟨r',kr',⟨_,ry⟩|⟨i,n,_,_,_,in',nk,_,_,_,_⟩⟩ := d
  · exact (ladderRankUnique lad kr' kr) ▸ ry
  · exact (off ⟨i,n,in',nk⟩).elim

theorem successorRosterKernel (H : ZF V) {w a L C E Q i j f g : V}
    (tw : tower w a L C E Q) (ja : le j a) (s : succ i j)
    (hf : RankedRoster w C i f) (hg : RankedRoster w C i g) :
    rel E j f g ↔ hit E i f g ∧ hit E i g f := by
  have cf := (successorDiagramRow H tw ja s f).mpr hf
  have cg := (successorDiagramRow H tw ja s g).mpr hg
  constructor
  · intro e
    rcases ((relSame H tw ja).mp e).2.2 with h|⟨k,sk,r,t⟩|h
    · exact (h.1 i ((s i).mpr (.inr rfl))).elim
    · have e := succUniq H sk s
      subst k
      exact ⟨r,t⟩
    · exact (h.1.2 ⟨i,s⟩).elim
  · exact fun h => (relSame H tw ja).mpr ⟨cf,cg,.inr (.inl ⟨i,s,h.1,h.2⟩)⟩

def AllRosterMatches (a E J S : V) : Prop :=
  ∀ i f g, i ∈ a → val J i f → val S i g → hit E i f g ∧ hit E i g f

/-- Packing at the actual nonzero limit a has exactly the mutual-match
kernel of the complete raw prefix, not just one selected roster. -/
theorem packedLimitReflect (H : ZF V) {w a L C E Q I K A M J S f g : V}
    (hw : omega w) (ha : ord a) (la : lim a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (_dom : ∀ k, LadderDomain L a k ↔ k ∈ w)
    (hI : maps I a w) (hK : maps K w w) (ii : inj I) (ik : inj K)
    (high : ∀ i n k, val I i n → val K n k → ∃ t r, succ i t ∧ rel L a k r ∧ le t r)
    (hA : fam A (fun r => le r a)) (typeA : ∀ r z, val A r z → row C r z)
    (em : ∀ p z, val M p z ↔ LiftRecord C a p ∧ UniformLift w L A p z)
    (hJ : fam J (el a)) (jg : ∀ i f, val J i f → RankedRoster w C i f)
    (hS : fam S (el a)) (sg : ∀ i f, val S i f → RankedRoster w C i f)
    (cf : row C a f) (cg : row C a g)
    (pf : PackedLimitCode w L a I K A M J f) (pg : PackedLimitCode w L a I K A M S g) :
    rel E a f g ↔ AllRosterMatches a E J S := by
  have localKer (i n k t r x y u v : V) (in' : val I i n) (nk : val K n k)
      (kr : rel L a k r) (it : succ i t) (tr : le t r) (ix : val J i x) (iy : val S i y)
      (ku : val f k u) (kv : val g k v) : rel E r u v ↔ hit E i x y ∧ hit E i y x := by
    have ra : le r a := .inl (ladderRankBelow lad kr)
    have ta := leTrans ha tr ra
    have cx := (successorDiagramRow H tw ta it x).mpr (jg i x ix)
    have cy := (successorDiagramRow H tw ta it y).mpr (sg i y iy)
    have du := packedKnownOutput H lad ii ik hJ em kr in' nk it ix ((pf.2 k u).mp ku).2
    have dv := packedKnownOutput H lad ii ik hS em kr in' nk it iy ((pg.2 k v).mp kv).2
    have e := (liftOutputCorrect H hw ha lad tw hA typeA tr ra cx cy du dv).2.2
    exact e.trans (successorRosterKernel H tw ta it (jg i x ix) (sg i y iy))
  constructor
  · intro h i x y ia ix iy
    have same : ∀ k j v u, rel L a k j → val f k v → val g k u → rel E j v u := by
      rcases ((relSame H tw (.inr rfl)).mp h).2.2 with h'|⟨j,s,_,_⟩|h'
      · exact (la.1 h'.1).elim
      · exact (la.2 ⟨j,s⟩).elim
      · exact h'.2
    obtain ⟨n,in'⟩ := total hI ia
    obtain ⟨k,nk⟩ := total hK (typed hI in').2
    obtain ⟨t,r,it,kr,tr⟩ := high i n k in' nk
    obtain ⟨u,ku⟩ := total pf.1 (typed hK nk).2
    obtain ⟨v,kv⟩ := total pg.1 (typed hK nk).2
    exact (localKer i n k t r x y u v in' nk kr it tr ix iy ku kv).mp (same k r u v kr ku kv)
  · intro hall
    refine (relSame H tw (.inr rfl)).mpr ⟨cf,cg,.inr (.inr ⟨la,?_⟩)⟩
    intro k r u v kr ku kv
    by_cases on : OccupiedSlot I K k
    · obtain ⟨i,n,in',nk⟩ := on
      obtain ⟨t,r',it,kr',tr⟩ := high i n k in' nk
      have e := ladderRankUnique lad kr' kr
      subst r'
      have ia := (typed hI in').1
      obtain ⟨x,ix⟩ := total hJ ia
      obtain ⟨y,iy⟩ := total hS ia
      exact (localKer i n k t r x y u v in' nk kr it tr ix iy ku kv).mpr (hall i x y ia ix iy)
    · have au := packedDefaultOutput lad kr on ((pf.2 k u).mp ku).2
      have av := packedDefaultOutput lad kr on ((pg.2 k v).mp kv).2
      have e := unique hA av au
      subst v
      exact (towerEquiv H tw lad ha (.inl (ladderRankBelow lad kr))).1 u (typeA r u au)

end IU4102.Native
