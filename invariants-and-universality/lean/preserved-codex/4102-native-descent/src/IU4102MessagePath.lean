import IU4102CofinalMessages
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def ScheduledDigit (K B k y : V) : Prop := ∃ n, val K n k ∧ val B n y

def scheduledDigitF (K B k y : Nat) : F :=
  ex (both (valF (K+1) 0 (k+1)) (valF (B+1) 0 (y+1)))

theorem scheduledDigitS (s : Nat → V) (K B k y : Nat) :
    sat (scheduledDigitF K B k y) s ↔ ScheduledDigit (s K) (s B) (s k) (s y) := by
  simp only [scheduledDigitF,ScheduledDigit,exS,andS,valS,push]

def MessagePathDigit (p₀ d header dflt K B k y : V) : Prop :=
  (k ∈ d ∧ val p₀ k y) ∨ (k = d ∧ y = header) ∨
    (d ∈ k ∧ (ScheduledDigit K B k y ∨ ((¬ ∃ x, ScheduledDigit K B k x) ∧ y = dflt)))

def messagePathDigitF (p₀ d header dflt K B k y : Nat) : F :=
  alt (both (.mem k d) (valF p₀ k y)) <|
    alt (both (.eq k d) (.eq y header)) <| both (.mem d k) <|
      alt (scheduledDigitF K B k y) <|
        both (.imp (ex (scheduledDigitF (K+1) (B+1) (k+1) 0)) .bot) (.eq y dflt)

theorem messagePathDigitS (s : Nat → V) (p₀ d header dflt K B k y : Nat) :
    sat (messagePathDigitF p₀ d header dflt K B k y) s ↔ MessagePathDigit
      (s p₀) (s d) (s header) (s dflt) (s K) (s B) (s k) (s y) := by
  simp only [messagePathDigitF,MessagePathDigit,orS,andS,sat,valS,scheduledDigitS,exS,push,Not]

theorem scheduledDigitUnique {K B k x y : V} {D U : V → Prop}
    (ik : inj K) (gB : graph B D U) (sx : ScheduledDigit K B k x) (sy : ScheduledDigit K B k y) :
    x = y := by
  obtain ⟨n,nk,nx⟩ := sx
  obtain ⟨m,mk,my⟩ := sy
  have e := ik m n k mk nk
  subst m
  exact unique gB nx my

theorem messagePathDigitTotal (H : ZF V) {w p₀ d header dflt K B k : V} {D : V → Prop}
    (hw : omega w) (pre : maps p₀ d w) (dw : d ∈ w) (kw : k ∈ w)
    (gB : graph B D (el w)) (ik : inj K) :
    ∃ y, ∀ x, MessagePathDigit p₀ d header dflt K B k x ↔ x = y := by
  rcases comparable H (omegaOrd H hw) kw dw with (kd|kd)|dk
  · obtain ⟨y,e⟩ := pre.2 k kd
    refine ⟨y,fun x => ⟨?_,fun a => .inl ⟨kd,(e x).mpr a⟩⟩⟩
    rintro (⟨_,kx⟩|⟨a,_⟩|⟨dk,_⟩)
    · exact (e x).mp kx
    · exact (noSelfMem H d (a ▸ kd)).elim
    · exact (noSelfMem H k ((ordMember (omegaOrd H hw) kw).1 d dk k kd)).elim
  · subst k
    refine ⟨header,fun x => ⟨?_,fun a => .inr (.inl ⟨rfl,a⟩)⟩⟩
    rintro (⟨dd,_⟩|⟨_,a⟩|⟨dd,_⟩)
    · exact (noSelfMem H d dd).elim
    · exact a
    · exact (noSelfMem H d dd).elim
  · have pastEnd : k ∉ d := fun kd => noSelfMem H k ((ordMember (omegaOrd H hw) kw).1 d dk k kd)
    have neq : k ≠ d := fun a => noSelfMem H d (a ▸ dk)
    by_cases has : ∃ x, ScheduledDigit K B k x
    · obtain ⟨y,hy⟩ := has
      refine ⟨y,fun x => ⟨?_,fun a => .inr (.inr ⟨dk,.inl (a.symm ▸ hy)⟩)⟩⟩
      rintro (⟨kd,_⟩|⟨a,_⟩|⟨_,sx|⟨no,_⟩⟩)
      · exact (pastEnd kd).elim
      · exact (neq a).elim
      · exact scheduledDigitUnique ik gB sx hy
      · exact (no ⟨y,hy⟩).elim
    · refine ⟨dflt,fun x => ⟨?_,fun a => .inr (.inr ⟨dk,.inr ⟨has,a⟩⟩)⟩⟩
      rintro (⟨kd,_⟩|⟨a,_⟩|⟨_,sx|⟨_,e⟩⟩)
      · exact (pastEnd kd).elim
      · exact (neq a).elim
      · exact (has ⟨x,sx⟩).elim
      · exact e

/-- Actual raw path interleaving of a fixed word, one header, all
present scheduled terms, and only the designated default elsewhere.
Blank messages are absent from B; repeated requested ranks cause no
overwriting because their physical rung positions differ. -/
theorem actualScheduledMessagePath (H : ZF V)
    {w p₀ d header dflt K B : V} {D : V → Prop}
    (hw : omega w) (pre : maps p₀ d w) (dw : d ∈ w)
    (hw' : header ∈ w) (fw : dflt ∈ w) (gB : graph B D (el w)) (ik : inj K) :
    ∃ p, maps p w w ∧ ∀ k y, val p k y ↔ k ∈ w ∧ MessagePathDigit p₀ d header dflt K B k y := by
  refine makeGraph H ⟨w,fun _ => Iff.rfl⟩ (MessagePathDigit p₀ d header dflt K B)
    (ex (both (pairF 1 2 0) (messagePathDigitF 3 4 5 6 7 8 2 0)))
    (push p₀ (push d (push header (push dflt (push K fun _ => B)))))
    (by intros; simp only [exS,andS,pairS,messagePathDigitS,push]) ?_ ?_
  · rintro _ _ _ (⟨_,ky⟩|⟨_,e⟩|⟨_,⟨_,_,ny⟩|⟨_,e⟩⟩)
    · exact (typed pre ky).2
    · exact e.symm ▸ hw'
    · exact (typed gB ny).2
    · exact e.symm ▸ fw
  · intro k kw
    exact messagePathDigitTotal H hw pre dw kw gB ik

theorem scheduledMessagePathReads (H : ZF V)
    {w p₀ d h z K B p : V} {D : V → Prop}
    (hw : omega w) (dw : d ∈ w) (pre : maps p₀ d w) (gK : maps K w w)
    (_gB : graph B D (el w)) (gp : maps p w w)
    (late : ∀ n k, val K n k → d ∈ k)
    (ep : ∀ k y, val p k y ↔ k ∈ w ∧ MessagePathDigit p₀ d h z K B k y) :
    past p d p₀ ∧ val p d h ∧
      (∀ n k y, val K n k → val B n y → val p k y) ∧
      ∀ k, k ∈ w → d ∈ k → (¬ ∃ x, ScheduledDigit K B k x) → val p k z := by
  refine ⟨?_,(ep d h).mpr ⟨dw,.inr (.inl ⟨rfl,rfl⟩)⟩,
    (fun n k y nk ny => (ep k y).mpr ⟨(typed gK nk).2,.inr (.inr ⟨late n k nk,.inl ⟨n,nk,ny⟩⟩)⟩),?_⟩
  · intro q
    constructor
    · intro qp
      obtain ⟨k,y,kd,_,pq⟩ := pre.1 q qp
      have ky := (ep k y).mpr ⟨(omegaOrd H hw).1 d dw k kd,.inl ⟨kd,q,qp,pq⟩⟩
      obtain ⟨q',q'p,pq'⟩ := ky
      exact ⟨(pairEq H pq pq').symm ▸ q'p,k,kd,y,pq⟩
    · rintro ⟨qp,k,kd,y,pq⟩
      obtain ⟨x,kx⟩ := total pre kd
      have ky := show val p k y from ⟨q,qp,pq⟩
      have kx' := (ep k x).mpr ⟨(typed gp ky).1,.inl ⟨kd,kx⟩⟩
      have e := unique gp kx' ky
      subst x
      obtain ⟨q',qp',pq'⟩ := kx
      exact (pairEq H pq pq').symm ▸ qp'
  · intro k kw dk blank
    exact (ep k z).mpr ⟨kw,.inr (.inr ⟨dk,.inr ⟨blank,rfl⟩⟩)⟩

end IU4102.Native
