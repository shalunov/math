import IU4102ActualRawPathKernel
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

theorem descendantRunUnique (H : ZF V) {w L U z p R S : V} (hw : omega w) (zz : void z)
    (r : DescendantRun w L U z p R) (s : DescendantRun w L U z p S) : R = S := by
  have h : ∀ i, i ∈ w → WalkStageEqual R S i := by
    refine stepInduction H hw (WalkStageEqual R S) (walkStageEqualF 1 2 0)
      (push R fun _ => S) (by intros; simp only [walkStageEqualS,push]) ?_ ?_
    · intro n _ vn X Y nX nY
      have e := emptyEq H vn zz
      subst n
      obtain ⟨A,pA,ta⟩ := r.2.1
      obtain ⟨B,pB,tb⟩ := s.2.1
      have X' := unique r.1 nX pA
      have Y' := unique s.1 nY pB
      subst X; subst Y
      exact ext H fun x => (ta x).trans (tb x).symm
    · intro k n kw _ kn ih X Y nX nY
      obtain ⟨A,kA⟩ := total r.1 kw
      obtain ⟨B,kB⟩ := total s.1 kw
      have e := ih A B kA kB
      subst B
      exact ext H fun x => (r.2.2 k n A X kn kA nX x).trans (s.2.2 k n A Y kn kB nY x).symm
  refine graphValUnique H r.1 s.1 fun i x => ⟨?_,?_⟩
  · intro ix
    have iw := (typed r.1 ix).1
    obtain ⟨y,iy⟩ := total s.1 iw
    exact (h i iw x y ix iy).symm ▸ iy
  · intro ix
    have iw := (typed s.1 ix).1
    obtain ⟨y,iy⟩ := total r.1 iw
    exact (h i iw y x iy ix) ▸ iy

def FirstWordName (w L U z root J q n : V) : Prop :=
  firstOn w (CandidateWordIndex w L U z root J q) n

def firstWordNameF (w L U z root J q n : Nat) : F :=
  both (.mem n w) <| both (candidateWordIndexF w L U z root J q n) <|
    .all <| .imp (.mem 0 (n+1)) <|
      .imp (candidateWordIndexF (w+1) (L+1) (U+1) (z+1) (root+1) (J+1) (q+1) 0) .bot

theorem firstWordNameS (s : Nat → V) (w L U z root J q n : Nat) :
    sat (firstWordNameF w L U z root J q n) s ↔ FirstWordName
      (s w) (s L) (s U) (s z) (s root) (s J) (s q) (s n) := by
  simp only [firstWordNameF,FirstWordName,firstOn,andS,sat,candidateWordIndexS,push,Not]

/-- Unlike separate existence of countability witnesses, this chooses
the unique minimum name of every descendant in one *fixed global*
word numbering. The same normalization can therefore be used
uniformly for all source codes. -/
theorem actualFirstWordNames (H : ZF V) {w a L C E Q U z root D X J : V}
    (hw : omega w) (lad : ladder w a L) (tw : tower w a L C E Q)
    (slots : ∀ i, le i a → lim i → ∀ n, LadderDomain L i n ↔ n ∈ w)
    (zz : void z) (ru : root ∈ U) (dom : ∀ p, p ∈ U ↔ RankedCode C a p)
    (run : DescendantRun w L U z root D) (dx : ∀ q, q ∈ X ↔ IsDescendant D q)
    (gJ : graph J (history w) (el w)) (iJ : inj J) :
    ∃ I, graph I (el X) (el w) ∧ inj I ∧ ∀ q n, val I q n ↔ q ∈ X ∧ FirstWordName w L U z root J q n := by
  have ow := omegaOrd H hw
  have hit (q : V) (qX : q ∈ X) : ∃ n, n ∈ w ∧ CandidateWordIndex w L U z root J q n := by
    obtain ⟨m,P,mp,qp⟩ := (dx q).mp qX
    have mw := (typed run.1 mp).1
    obtain ⟨h,read⟩ := allDescendantsReachedByWords H hw lad tw slots zz ru dom run m mw P q mp qp
    obtain ⟨n,hn⟩ := total gJ ⟨m,mw,read.1⟩
    exact ⟨n,(typed gJ hn).2,h,hn,m,mw,read⟩
  obtain ⟨I,gI,eI⟩ := makeGraph H ⟨X,fun _ => Iff.rfl⟩ (FirstWordName w L U z root J)
    (ex (both (pairF 1 2 0) (firstWordNameF 3 4 5 6 7 8 2 0)))
    (push w (push L (push U (push z (push root fun _ => J)))))
    (by intros; simp only [exS,andS,pairS,firstWordNameS,push]) (fun _ _ _ h => h.1) (by
      intro q qX
      obtain ⟨n,hn⟩ := firstExists H ow (CandidateWordIndex w L U z root J q)
        (candidateWordIndexF 1 2 3 4 5 6 7 0)
        (push w (push L (push U (push z (push root (push J fun _ => q))))))
        (by intros; simp only [candidateWordIndexS,push]) (hit q qX)
      exact ⟨n,fun k => ⟨fun p => firstUnique H ow p hn,fun e => e.symm ▸ hn⟩⟩)
  refine ⟨I,gI,?_,eI⟩
  intro x y n xn yn
  obtain ⟨h,jh,k,kw,rx⟩ := ((eI x n).mp xn).2.2.1
  obtain ⟨h',jh',m,mw,ry⟩ := ((eI y n).mp yn).2.2.1
  have e := iJ h' h n jh' jh
  subst h'
  exact finiteCodeWalkEndpoint H hw lad tw zz kw dom rx ry

end IU4102.Native
