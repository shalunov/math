import IU4102PhysicalChildSupply
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- Freshness in the *value* roster, not freshness of enumeration
indices (which would be false with repeated values). -/
def FreshSlot (E r f F' k : V) : Prop :=
  ∃ x, val f k x ∧ ∀ n j y, val F' n j → val f j y → ¬ rel E r x y

def freshSlotF (E r f F' k : Nat) : F :=
  ex <| both (valF (f+1) (k+1) 0) <|
    .all <| .all <| .all <|
      .imp (valF (F'+4) 2 1) (.imp (valF (f+4) 1 0) (.imp (relF (E+4) (r+4) 3 0) .bot))

theorem freshSlotS (s : Nat → V) (E r f F' k : Nat) :
    sat (freshSlotF E r f F' k) s ↔ FreshSlot (s E) (s r) (s f) (s F') (s k) := by
  simp only [freshSlotF,FreshSlot,exS,andS,valS,sat,relS,push,Not]

def MinFreshSlot (E r f F' k : V) : Prop :=
  FreshSlot E r f F' k ∧ ∀ l, l ∈ k → ¬ FreshSlot E r f F' l

def minFreshSlotF (E r f F' k : Nat) : F :=
  both (freshSlotF E r f F' k) <|
    .all (.imp (.mem 0 (k+1)) (.imp (freshSlotF (E+1) (r+1) (f+1) (F'+1) 0) .bot))

theorem minFreshSlotS (s : Nat → V) (E r f F' k : Nat) :
    sat (minFreshSlotF E r f F' k) s ↔ MinFreshSlot (s E) (s r) (s f) (s F') (s k) := by
  simp only [minFreshSlotF,MinFreshSlot,andS,freshSlotS,sat,push,Not]

def InfiniteValueRoster (w E r f : V) : Prop :=
  ∀ n, n ∈ w → ∀ h, maps h n w → ∃ k, k ∈ w ∧ FreshSlot E r f h k

theorem freshSlotMinimum (H : ZF V) {w E r f h : V} (hw : omega w)
    (exists' : ∃ k, k ∈ w ∧ FreshSlot E r f h k) :
    ∃ k, k ∈ w ∧ ∀ l, l ∈ w → (MinFreshSlot E r f h l ↔ l = k) := by
  obtain ⟨A,eA⟩ := sep H w (FreshSlot E r f h) (freshSlotF 1 2 3 4 0)
    (push E (push r (push f fun _ => h))) (by intros; simp only [freshSlotS,push])
  obtain ⟨l,lw,hl⟩ := exists'
  obtain ⟨k,kA,mk⟩ := H.2.1 A (fun no => no l ((eA l).mpr ⟨lw,hl⟩))
  obtain ⟨kw,hk⟩ := (eA k).mp kA
  have m : MinFreshSlot E r f h k :=
    ⟨hk,fun j jk hj => mk j jk ((eA j).mpr ⟨(omegaOrd H hw).1 k kw j jk,hj⟩)⟩
  refine ⟨k,kw,fun v vw => ⟨?_,fun e => e.symm ▸ m⟩⟩
  intro hv
  rcases comparable H (omegaOrd H hw) vw kw with (e|e)|e
  · exact (m.2 v e hv.1).elim
  · exact e
  · exact (hv.2 k e hk).elim

def DistinctRosterSlots (w E r f J : V) : Prop :=
  maps J w w ∧ ∀ i j k l x y, val J i k → val J j l → val f k x → val f l y →
    (rel E r x y ↔ i = j)

/-- A first-free successor with infinitely many genuinely distinct
preceding values has a single internal natural enumeration of
distinct old values. It avoids any choice of representatives and
works in the presence of repeated slots in the fixed prefix. -/
theorem actualDistinctOldRoster (H : ZF V) {w a L C E Q r f : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ra : le r a) (gf : RankedRoster w C r f) (inf : InfiniteValueRoster w E r f) :
    ∃ J, DistinctRosterSlots w E r f J := by
  let D : V → V → V → Prop := fun _ h k => MinFreshSlot E r f h k
  obtain ⟨J,gJ,rec⟩ := play H (omegaOrd H hw) D (minFreshSlotF 3 4 5 1 0)
    (push E (push r fun _ => f)) (by intros; simp only [D,minFreshSlotS,push])
    (fun n nw h gh => freshSlotMinimum H hw (inf n nw h gh))
  have eq := towerEquiv H tw lad ha ra
  have distinct {i j k l x y : V} (ij : i ∈ j)
      (ik : val J i k) (jl : val J j l) (kx : val f k x) (ly : val f l y) :
        ¬ rel E r y x := by
    obtain ⟨h,jh⟩ := pastExists H J j
    obtain ⟨y',ly',neq⟩ := (rec j (typed gJ jl).1 h jh l jl).1
    have e := unique gf ly' ly
    subst y'
    exact neq i k x ((valPast jh).mpr ⟨ij,ik⟩) kx
  refine ⟨J,gJ,?_⟩
  intro i j k l x y ik jl kx ly
  constructor
  · intro e
    rcases comparable H (omegaOrd H hw) (typed gJ ik).1 (typed gJ jl).1 with (ij|same)|ji
    · exact (distinct ij ik jl kx ly (eq.2.1 x y e)).elim
    · exact same
    · exact (distinct ji jl ik ly kx e).elim
  · intro e
    subst j
    have e := unique gJ jl ik
    subst l
    have e := unique gf ly kx
    subst y
    exact eq.1 x (typed gf kx).2

end IU4102.Native
