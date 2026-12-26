import IU4102AnchoredRealMask
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def TagIterStep (G H x n T y : V) : Prop :=
  (void n ∧ val H x y) ∨ ∃ k u, succ k n ∧ val T k u ∧ val G u y

def tagIterStepF (G H x n T y : Nat) : F :=
  alt (both (voidF n) (valF H x y)) <| ex <| ex <|
    both (succF 1 (n+2)) (both (valF (T+2) 1 0) (valF (G+2) 0 (y+2)))

theorem tagIterStepS (s : Nat → V) (G H x n T y : Nat) :
    sat (tagIterStepF G H x n T y) s ↔ TagIterStep (s G) (s H) (s x) (s n) (s T) (s y) := by
  simp only [tagIterStepF,TagIterStep,orS,andS,voidS,valS,exS,succS,push]

def NaturalTagRun (w C r G H z x T : V) : Prop :=
  RankedRoster w C r T ∧ (∀ y, val T z y ↔ val H x y) ∧
    ∀ k n u y, succ k n → val T k u → val T n y → val G u y

def naturalTagRunF (w C r G H z x T : Nat) : F :=
  both (rankedRosterF w C r T) <|
    both (.all (iffF (valF (T+1) (z+1) 0) (valF (H+1) (x+1) 0))) <|
      .all <| .all <| .all <| .all <| .imp (succF 3 2) <|
        .imp (valF (T+4) 3 1) <| .imp (valF (T+4) 2 0) (valF (G+4) 1 0)

theorem naturalTagRunS (s : Nat → V) (w C r G H z x T : Nat) :
    sat (naturalTagRunF w C r G H z x T) s ↔ NaturalTagRun
      (s w) (s C) (s r) (s G) (s H) (s z) (s x) (s T) := by
  simp only [naturalTagRunF,NaturalTagRun,andS,rankedRosterS,sat,iffS,valS,succS,push]

/-- Coding the discrete natural tag n by the prefix-free word
1^n0, all iterations internal to the given ω, including in a
nonstandard model. -/
theorem actualNaturalTagRun (H : ZF V) {w a L C E Q r G K z x : V}
    (hw : omega w) (zw : z ∈ w) (zz : void z) (tw : tower w a L C E Q) (ra : le r a)
    (tags : BinaryRankTags C E r G K) (cx : row C r x) :
    ∃ T, NaturalTagRun w C r G K z x T := by
  obtain ⟨B,hB⟩ := rowSet tw.1 ra
  have typ : (fun y => y ∈ B) = row C r := funext fun y => propext (hB y)
  have fn : stepFn (TagIterStep G K x) w B := by
    intro n nw T g
    rcases natCases H hw n nw with vz|⟨k,_,kn⟩
    · obtain ⟨y,ye⟩ := tags.second.2 x cx
      refine ⟨y,(hB y).mpr (typed tags.second ((ye y).mpr rfl)).2,fun t _ => ⟨?_,?_⟩⟩
      · rintro (⟨_,v⟩|⟨k,u,s,_,_⟩)
        · exact (ye t).mp v
        · exact (vz k (succMem s)).elim
      · exact fun e => .inl ⟨vz,(ye t).mpr e⟩
    · obtain ⟨u,ku⟩ := total g (succMem kn)
      obtain ⟨y,ye⟩ := tags.first.2 u ((hB u).mp (typed g ku).2)
      refine ⟨y,(hB y).mpr (typed tags.first ((ye y).mpr rfl)).2,fun t _ => ⟨?_,?_⟩⟩
      · rintro (⟨vz,_⟩|⟨k',u',kn',ku',v⟩)
        · exact (vz k (succMem kn)).elim
        · have e := succUniq H kn' kn
          subst k'
          have e := unique g ku' ku
          subst u'
          exact (ye t).mp v
      · exact fun e => .inr ⟨k,u,kn,ku,(ye t).mpr e⟩
  obtain ⟨T,gT,rec⟩ := play H (omegaOrd H hw) (TagIterStep G K x) (tagIterStepF 3 4 5 2 1 0)
    (push G (push K fun _ => x)) (by intros; simp only [tagIterStepS,push]) fn
  refine ⟨T,(show graph T (el w) (row C r) from typ ▸ gT),?_ ,?_⟩
  · obtain ⟨R,rT⟩ := pastExists H T z
    have forward (u : V) (zu : val T z u) : val K x u := by
      rcases rec z zw R rT u zu with ⟨_,v⟩|⟨k,_,s,_,_⟩
      · exact v
      · exact (zz k (succMem s)).elim
    intro u
    exact ⟨forward u,fun v => by
      obtain ⟨y,zy⟩ := total gT zw
      exact (unique tags.second (forward y zy) v) ▸ zy⟩
  · intro k n u v s ku nv
    obtain ⟨R,rT⟩ := pastExists H T n
    rcases rec n (typed gT nv).1 R rT v nv with ⟨vn,_⟩|⟨k',t,s',kt,tv⟩
    · exact (vn k (succMem s)).elim
    · have e := succUniq H s' s
      subst k'
      have e := unique gT ((valPast rT).mp kt).2 ku
      exact e ▸ tv

def NaturalTagCompare (w E r S T x y n : V) : Prop :=
  ∀ m u v, m ∈ w → val S n u → val T m v → (rel E r u v ↔ n = m ∧ rel E r x y)

def naturalTagCompareF (w E r S T x y n : Nat) : F :=
  .all <| .all <| .all <| .imp (.mem 2 (w+3)) <|
    .imp (valF (S+3) (n+3) 1) <| .imp (valF (T+3) 2 0) <|
    iffF (relF (E+3) (r+3) 1 0) (both (.eq (n+3) 2) (relF (E+3) (r+3) (x+3) (y+3)))

theorem naturalTagCompareS (s : Nat → V) (w E r S T x y n : Nat) :
    sat (naturalTagCompareF w E r S T x y n) s ↔ NaturalTagCompare
      (s w) (s E) (s r) (s S) (s T) (s x) (s y) (s n) := by
  simp only [naturalTagCompareF,NaturalTagCompare,sat,valS,iffS,relS,andS,push]

theorem naturalTagReadExact (H : ZF V) {w a L C E Q r G K z x y S T : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q) (ra : le r a)
    (zz : void z) (tag : BinaryRankTags C E r G K)
    (hS : NaturalTagRun w C r G K z x S) (hT : NaturalTagRun w C r G K z y T) :
    ∀ n, n ∈ w → NaturalTagCompare w E r S T x y n := by
  have eq := towerEquiv H tw lad ha ra
  refine stepInduction H hw (NaturalTagCompare w E r S T x y)
    (naturalTagCompareF 1 2 3 4 5 6 7 0)
    (push w (push E (push r (push S (push T (push x fun _ => y))))))
    (by intros; simp only [naturalTagCompareS,push]) ?_ ?_
  · intro n _ vn m u v mw nu mv
    have e := emptyEq H vn zz
    subst n
    rcases natCases H hw m mw with vm|⟨j,jw,jm⟩
    · have e := emptyEq H vm zz
      subst m
      exact (tag.secondEq x y u v (hS.2.1 u |>.mp nu) (hT.2.1 v |>.mp mv)).trans
        (and_iff_right rfl).symm
    · obtain ⟨b,jb⟩ := total hT.1 jw
      exact ⟨fun uv => (tag.apart b x v u (hT.2.2 j m b v jm jb mv)
        ((hS.2.1 u).mp nu) (eq.2.1 u v uv)).elim,
        fun ⟨e,_⟩ => (zz j (e.symm ▸ succMem jm)).elim⟩
  · intro k n kw _ kn ih m u v mw nu mv
    obtain ⟨b,kb⟩ := total hS.1 kw
    have bu := hS.2.2 k n b u kn kb nu
    rcases natCases H hw m mw with vm|⟨j,jw,jm⟩
    · have e := emptyEq H vm zz
      subst m
      exact ⟨fun uv => (tag.apart b y u v bu ((hT.2.1 v).mp mv) uv).elim,
        fun ⟨e,_⟩ => (zz k (e ▸ succMem kn)).elim⟩
    · obtain ⟨c,jc⟩ := total hT.1 jw
      exact (tag.firstEq b c u v bu (hT.2.2 j m c v jm jc mv)).trans
        ((ih j b c jw kb jc).trans (and_congr_left fun _ =>
          ⟨fun e => succEq H (e ▸ kn) jm,
            fun e => succUniq H (e ▸ kn) jm⟩))

end IU4102.Native
