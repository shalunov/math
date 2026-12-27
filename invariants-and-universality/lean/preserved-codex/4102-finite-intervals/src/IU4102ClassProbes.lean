import IU4102EdgeProbe
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def Probe (L P B N i D k n m : V) : Prop :=
  ∃ J f x, val B D J ∧ val J i f ∧ val f k x ∧
    ((void i ∧ val x n m) ∨ (lim i ∧ RelativeLimitDigit N L i x n m) ∨
     ((∃ j, succ j i) ∧ EdgeProbe N P D J i k n m))

def probeF (L P B N i D k n m : Nat) : F :=
  ex <| ex <| ex <| both (valF (B+3) (D+3) 2) <| both (valF 2 (i+3) 1) <|
    both (valF 1 (k+3) 0) <| alt (both (voidF (i+3)) (valF 0 (n+3) (m+3))) <|
    alt (both (limF (i+3)) (relativeLimitDigitF (N+3) (L+3) (i+3) 0 (n+3) (m+3)))
      (both (ex (succF 0 (i+4))) (edgeProbeF (N+3) (P+3) (D+3) 2 (i+3) (k+3) (n+3) (m+3)))

theorem probeS (s : Nat → V) (L P B N i D k n m : Nat) :
    sat (probeF L P B N i D k n m) s ↔
      Probe (s L) (s P) (s B) (s N) (s i) (s D) (s k) (s n) (s m) := by
  simp only [probeF,Probe,exS,andS,valS,orS,voidS,limS,relativeLimitDigitS,succS,edgeProbeS,push]

def ProbeEq (w L P B N i D k D' l : V) : Prop :=
  ∀ n m, n ∈ w → m ∈ w → (Probe L P B N i D k n m ↔ Probe L P B N i D' l n m)

theorem probeRead {w a L W C E A G K M P X B N i D k n m J f x : V}
    (b : FixedBank w a L C E W P A G K M X B)
    (dj : val B D J) (jf : val J i f) (kx : val f k x) :
    Probe L P B N i D k n m ↔ ((void i ∧ val x n m) ∨
      (lim i ∧ RelativeLimitDigit N L i x n m) ∨
      ((∃ j, succ j i) ∧ EdgeProbe N P D J i k n m)) := by
  refine ⟨?_,fun h => ⟨J,f,x,dj,jf,kx,h⟩⟩
  rintro ⟨J',g,y,dj',jg,ky,e⟩
  have ej := unique b.family dj' dj
  subst J'
  have ev := ((b.eval D J).mp dj).2
  have ef := unique ev.1 jg jf
  subst g
  have ex' := unique (ev.2 i f (typed ev.1 jf).1 jf).choose_spec.2.1 ky kx
  subst y
  exact e

theorem omegaGraphExt (H : ZF V) {w x y : V} (gx : maps x w w) (gy : maps y w w) :
    x = y ↔ ∀ n m, n ∈ w → m ∈ w → (val x n m ↔ val y n m) := by
  constructor
  · rintro rfl _ _ _ _
    exact Iff.rfl
  · intro e
    exact graphValUnique H gx gy fun n m =>
      ⟨fun v => (e n m (typed gx v).1 (typed gx v).2).mp v,
       fun v => (e n m (typed gy v).1 (typed gy v).2).mpr v⟩

def ReadsClass (C E w L P B N i D₀ X R : V) : Prop :=
  ∀ D D' J J' f g k l x y, D ∈ X → D' ∈ X → meet R i D₀ D → meet R i D₀ D' →
    val B D J → val B D' J' → val J i f → val J' i g → val f k x → val g l y →
    row C i x → row C i y → (rel E i x y ↔ ProbeEq w L P B N i D k D' l)

/-- For all diagrams in an arbitrary fixed prefix class, compare a pair
of new slot values by a countable matrix of observations in the model. -/
theorem classProbes (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O i D₀ J₀ : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ia : i ∈ a) (anchor : val B D₀ J₀) :
    ∃ N, ReadsClass C E w L P B N i D₀ X R := by
  have cut := fun x y hx hy => h.cut (ha.1 i ia) (x := x) (y := y) hx hy
  by_cases zi : void i
  · refine ⟨J₀,?_⟩
    intro D D' J J' f g k l x y _ _ _ _ dj dj' jf jg kx ly cx cy
    have gx : maps x w w := retype ((zeroCode tw (.inl ia) zi).mp cx)
      (fun _ _ v => bitsInsideOmega H hw (typed ((zeroCode tw (.inl ia) zi).mp cx) v).2)
    have gy : maps y w w := retype ((zeroCode tw (.inl ia) zi).mp cy)
      (fun _ _ v => bitsInsideOmega H hw (typed ((zeroCode tw (.inl ia) zi).mp cy) v).2)
    have nl : ¬ lim i := fun h => h.1 zi
    have ns : ¬ ∃ j, succ j i := fun ⟨j,s⟩ => zi j (succMem s)
    have eq : rel E i x y ↔ x = y := ((rankZeroEquality H tw (.inl ia) zi).trans
      ⟨fun s => s.2.2,fun e => ⟨cx,cy,e⟩⟩)
    simp only [ProbeEq,probeRead h.toFixedBank dj jf kx,probeRead h.toFixedBank dj' jg ly,zi,nl,ns,
      true_and,false_and,or_false,eq]
    exact omegaGraphExt H gx gy
  by_cases si : ∃ j, succ j i
  · obtain ⟨j,sj⟩ := si
    have nl : ¬ lim i := fun h => h.2 ⟨j,sj⟩
    obtain ⟨N,gN,cover,names⟩ := wholePrefixDictionary H hw ha lad tw h.family h.eval cut (.inl ia) anchor
    refine ⟨N,?_⟩
    intro D D' J J' f g k l x y dx dx' rd rd' dj dj' jf jg kx ly _ _
    have ev := ((h.eval D J).mp dj).2
    have ev' := ((h.eval D' J').mp dj').2
    have read {T Z f : V} (run : RawEvaluation w C a L W A G K M P T Z) (zf : val Z i f) :
        ∃ V₀, past Z i V₀ ∧ RawSuccessorAt w C A G K M P T i j V₀ f := by
      obtain ⟨V₀,p,_,st⟩ := run.2 i f ia zf
      rcases st with ⟨e,_⟩|⟨_,⟨v,_⟩|⟨j',sj',s⟩|⟨li,_⟩⟩
      · exact (noSelfMem H a (e ▸ ia)).elim
      · exact (zi v).elim
      · exact ⟨V₀,p,(succUniq H sj' sj) ▸ s⟩
      · exact (nl li).elim
    obtain ⟨V₀,pr,vf⟩ := read ev jf
    obtain ⟨V₁,ps,vg⟩ := read ev' jg
    have succ' : ∃ j, succ j i := ⟨j,sj⟩
    simp only [ProbeEq,probeRead h.toFixedBank dj jf kx,probeRead h.toFixedBank dj' jg ly,zi,nl,succ',
      false_and,true_and,false_or]
    exact edgeProbeKernel H hw ha lad tw h.toFixedHardware ia sj gN names
      ((h.raw D).mp dx) ((h.raw D').mp dx') ev ev' pr ps
      (fun r t m u => cover D J r t m u dx rd dj) (fun r t m u => cover D' J' r t m u dx' rd' dj')
      vf vg kx ly
  · have li : lim i := ⟨zi,si⟩
    obtain ⟨N,_,encode,reflect⟩ := actualRelativeLimitBase H hw ha lad tw h.family h.eval cut
      ia li (h.layout.omegaSlots i ia li) anchor
    refine ⟨N,?_⟩
    intro D D' J J' f g k l x y dx dx' rd rd' dj dj' jf jg kx ly cx cy
    obtain ⟨r,hr⟩ := encode D J f k x dx rd dj jf kx
    obtain ⟨s,hs⟩ := encode D' J' g l y dx' rd' dj' jg ly
    refine (reflect x y r s cx cy hr hs).symm.trans ((omegaGraphExt H hr.1 hs.1).trans ?_)
    simp only [ProbeEq,probeRead h.toFixedBank dj jf kx,probeRead h.toFixedBank dj' jg ly,zi,si,li,
      false_and,true_and,false_or,or_false]
    exact forall_congr' fun n => forall_congr' fun m => imp_congr_right fun nw =>
      imp_congr_right fun _ => iff_congr ((hr.2 n m).trans (and_iff_right nw))
        ((hs.2 n m).trans (and_iff_right nw))

end IU4102.Native
