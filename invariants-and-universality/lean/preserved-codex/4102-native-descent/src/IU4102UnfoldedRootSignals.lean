import IU4102CountableUnfolding
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def SeenLabel (C E r f U : V) : Prop := ∃ k x, val f k x ∧ RankRead C E r x U

def seenLabelF (C E r f U : Nat) : F :=
  ex (ex (both (valF (f+2) 1 0) (rankReadF (C+2) (E+2) (r+2) 0 (U+2))))

theorem seenLabelS (s : Nat → V) (C E r f U : Nat) :
    sat (seenLabelF C E r f U) s ↔ SeenLabel (s C) (s E) (s r) (s f) (s U) := by
  simp only [seenLabelF,SeenLabel,exS,andS,valS,rankReadS,push]

theorem successorSeenLabels (H : ZF V) {w a L C E Q t r f g : V}
    (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ta : le t a) (st : succ r t) (cf : row C t f) (cg : row C t g) :
    rel E t f g ↔ ∀ U, SeenLabel C E r f U ↔ SeenLabel C E r g U := by
  have b : le r a := .inl (subOfLe ha ta r ((st r).mpr (.inr rfl)))
  have hf := (successorDiagramRow H tw ta st f).mp cf
  have hg := (successorDiagramRow H tw ta st g).mp cg
  obtain ⟨X,eX⟩ := rosterLabelSetExists H hf (rowSet tw.1 b)
  obtain ⟨Y,eY⟩ := rosterLabelSetExists H hg (rowSet tw.1 b)
  have x := (eX X).mpr rfl
  have y := (eY Y).mpr rfl
  exact ((successorRosterKernel H tw ta st hf hg).trans
    (rosterLabelSetReflect H ha lad tw b hg hf x y).symm).trans ⟨
      fun e U => (x U).symm.trans ((show U ∈ X ↔ U ∈ Y by rw [e]).trans (y U)),
      fun t => ext H fun U => (x U).trans ((t U).trans (y U).symm)⟩

/-- The distinct terminal root marks in the printed unfolding. At a
successor the signal is the rank-a−1 member set. At a limit each actual
ladder coordinate is a positive successor and contributes the member
set one rank below that coordinate, marked with its coordinate index. -/
def RootSignal (L C E a z f n r U : V) : Prop :=
  (n = z ∧ succ r a ∧ SeenLabel C E r f U) ∨
    (lim a ∧ ∃ j t, rel L a n j ∧ succ r j ∧ val f n t ∧ SeenLabel C E r t U)

def rootSignalF (L C E a z f n r U : Nat) : F :=
  alt (both (.eq n z) (both (succF r a) (seenLabelF C E r f U))) <|
    both (limF a) <| ex <| ex <| both (relF (L+2) (a+2) (n+2) 1) <|
      both (succF (r+2) 1) <| both (valF (f+2) (n+2) 0) (seenLabelF (C+2) (E+2) (r+2) 0 (U+2))

theorem rootSignalS (s : Nat → V) (L C E a z f n r U : Nat) :
    sat (rootSignalF L C E a z f n r U) s ↔ RootSignal
      (s L) (s C) (s E) (s a) (s z) (s f) (s n) (s r) (s U) := by
  simp only [rootSignalF,RootSignal,orS,andS,sat,succS,seenLabelS,limS,exS,relS,valS,push]

theorem tripleRankIsSucc (H : ZF V) {w a z y : V} (hw : omega w) (zz : void z)
    (h : TripleRank w a z y) :
    ∃ r, succ r y := by
  obtain ⟨t,b,f,n,_,_,_,nw,nz,hf,ny⟩ := h
  rcases natCases H hw n nw with ez|⟨k,kw,sk⟩
  · exact (nz (emptyEq H ez zz)).elim
  · obtain ⟨x,kx⟩ := total hf.1 kw
    obtain ⟨_,r,_,_,sy⟩ := hf.2.2 k n x y sk kx ny
    exact ⟨r,sy⟩

theorem successorRootSignalAt (H : ZF V) {L C E a z f n r b U : V} (s : succ b a) :
    RootSignal L C E a z f n r U ↔ n = z ∧ r = b ∧ SeenLabel C E b f U := by
  constructor
  · rintro (⟨e,s',q⟩|⟨li,_⟩)
    · have rb := succUniq H s' s
      subst r
      exact ⟨e,rfl,q⟩
    · exact (li.2 ⟨b,s⟩).elim
  · rintro ⟨e,rfl,h⟩
    exact .inl ⟨e,s,h⟩

theorem limitRootSignalAt (_H : ZF V) {w a L C E Q z f n b j u U : V}
    (_lad : ladder w a L) (tw : tower w a L C E Q) (la : lim a) (cf : row C a f)
    (nj : rel L a n j) (s : succ b j) (nu : val f n u) :
    RootSignal L C E a z f n b U ↔ SeenLabel C E b u U := by
  constructor
  · rintro (⟨_,s',_⟩|⟨_,j',u',nj',_,nu',h⟩)
    · exact (la.2 ⟨b,s'⟩).elim
    · exact (unique ((limitDiagramRow tw (.inr rfl) la f).mp cf).1 nu' nu) ▸ h
  · exact fun h => .inr ⟨la,j,u,nj,s,nu,h⟩

/-- Adding the marked roots recovers exactly the input class, even
though unmarked descendants alone intentionally forget occurrences
and ordering that do not belong to the original quotient. -/
theorem rootSignalsReflect (H : ZF V) {w a L C E Q z f g : V}
    (hw : omega w) (ha : ord a) (pa : ¬ void a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (zz : void z) (triples : ∀ n y, rel L a n y → TripleRank w a z y)
    (cf : row C a f) (cg : row C a g) :
    rel E a f g ↔ ∀ n r U, RootSignal L C E a z f n r U ↔ RootSignal L C E a z g n r U := by
  by_cases s : ∃ b, succ b a
  · obtain ⟨b,sb⟩ := s
    refine (successorSeenLabels H ha lad tw (.inr rfl) sb cf cg).trans ⟨?_,?_⟩
    · intro h n r U
      exact (successorRootSignalAt H sb).trans
        ((and_congr_right fun _ => and_congr_right fun _ => h U).trans (successorRootSignalAt H sb).symm)
    · intro h U
      exact ⟨fun d => ((successorRootSignalAt H sb).mp ((h z b U).mp
        ((successorRootSignalAt H sb).mpr ⟨rfl,rfl,d⟩))).2.2,
        fun d => ((successorRootSignalAt H sb).mp ((h z b U).mpr
        ((successorRootSignalAt H sb).mpr ⟨rfl,rfl,d⟩))).2.2⟩
  · have la : lim a := ⟨pa,s⟩
    have forward (f' g' : V) (cg' : row C a g') (h : rel E a f' g') (n r U : V) :
        RootSignal L C E a z f' n r U → RootSignal L C E a z g' n r U := by
      rintro (⟨_,s',_⟩|⟨_,j,t,nj,sj,ft,rs⟩)
      · exact (la.2 ⟨r,s'⟩).elim
      · obtain ⟨t',gt,tt⟩ := codeLimitChildTransport H tw (.inr rfl) la h nj ft
        have tj : le j a := .inl (ladderRankBelow lad nj)
        obtain ⟨ct,ct',_⟩ := (relSame H tw tj).mp tt
        exact (limitRootSignalAt H lad tw la cg' nj sj gt).mpr
          (((successorSeenLabels H ha lad tw tj sj ct ct').mp tt U).mp rs)
    refine ⟨fun e n r U => ⟨forward f g cg e n r U,
      forward g f cf ((towerEquiv H tw lad ha (.inr rfl)).2.1 f g e) n r U⟩,?_⟩
    intro h
    refine (relSame H tw (.inr rfl)).mpr ⟨cf,cg,.inr (.inr ⟨la,?_⟩)⟩
    intro n j u v nj nu nv
    obtain ⟨r,sr⟩ := tripleRankIsSucc H hw zz (triples n j nj)
    have ja : le j a := .inl (ladderRankBelow lad nj)
    have cu := ((limitDiagramRow tw (.inr rfl) la f).mp cf).2 n j u nj nu
    have cv := ((limitDiagramRow tw (.inr rfl) la g).mp cg).2 n j v nj nv
    exact (successorSeenLabels H ha lad tw ja sr cu cv).mpr fun U =>
      (limitRootSignalAt H lad tw la cf nj sr nu).symm.trans
        ((h n r U).trans (limitRootSignalAt H lad tw la cg nj sr nv))

end IU4102.Native
