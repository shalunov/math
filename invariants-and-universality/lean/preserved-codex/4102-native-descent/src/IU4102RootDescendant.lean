import IU4102UnfoldedRootSignals
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def RootCodeSource (L a z f n r x : V) : Prop :=
  (n = z ∧ succ r a ∧ ∃ k, val f k x) ∨
    (lim a ∧ ∃ j t, rel L a n j ∧ succ r j ∧ val f n t ∧ ∃ k, val t k x)

def rootCodeSourceF (L a z f n r x : Nat) : F :=
  alt (both (.eq n z) (both (succF r a) (ex (valF (f+1) 0 (x+1))))) <|
    both (limF a) <| ex <| ex <| both (relF (L+2) (a+2) (n+2) 1) <|
      both (succF (r+2) 1) <| both (valF (f+2) (n+2) 0) (ex (valF 1 0 (x+3)))

theorem rootCodeSourceS (s : Nat → V) (L a z f n r x : Nat) :
    sat (rootCodeSourceF L a z f n r x) s ↔
      RootCodeSource (s L) (s a) (s z) (s f) (s n) (s r) (s x) := by
  simp only [rootCodeSourceF,RootCodeSource,orS,andS,sat,exS,valS,relS,succS,limS,push]

theorem rootCodeSourceLabel {L C E a z f n r U : V} :
    RootSignal L C E a z f n r U ↔
      ∃ x, RootCodeSource L a z f n r x ∧ RankRead C E r x U := by
  constructor
  · rintro (⟨e,ss,k,x,kx,xU⟩|⟨la,j,t,nj,sj,nt,k,x,kx,xU⟩)
    · exact ⟨x,.inl ⟨e,ss,k,kx⟩,xU⟩
    · exact ⟨x,.inr ⟨la,j,t,nj,sj,nt,k,kx⟩,xU⟩
  · rintro ⟨x,(⟨e,s,k,kx⟩|⟨la,j,t,nj,sj,nt,k,kx⟩),rU⟩
    · exact .inl ⟨e,s,k,x,kx,rU⟩
    · exact .inr ⟨la,j,t,nj,sj,nt,k,x,kx,rU⟩

theorem descendantRoot {w L U z p D : V} (hD : DescendantRun w L U z p D) :
    IsDescendant D p := by
  obtain ⟨S,zs,eS⟩ := hD.2.1
  exact ⟨z,S,zs,(eS p).mpr (.inl rfl)⟩

theorem descendantChild {w L U z p D x y : V} (hw : omega w)
    (hD : DescendantRun w L U z p D) (dx : IsDescendant D x)
    (yu : y ∈ U) (child : ChildPair L x y) : IsDescendant D y := by
  obtain ⟨n,S,ns,xS⟩ := dx
  obtain ⟨k,kw,sk⟩ := hw.1.2 n (typed hD.1 ns).1
  obtain ⟨T,kt⟩ := total hD.1 kw
  exact ⟨k,T,kt,(hD.2.2 n k S T sk ns kt y).mpr ⟨yu,x,xS,child⟩⟩

/-- The actual tagged root exposures of a top value occupy one or
two steps in its literal downward run and are therefore part of the
same single countable carrier as all ordinary letters. -/
theorem rootCodeSourceDescendant (H : ZF V)
    {w a L C E Q U z f p D n r x q : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (domain : ∀ p, p ∈ U ↔ RankedCode C a p) (cf : row C a f) (pf : pair p a f)
    (hD : DescendantRun w L U z p D) (rx : pair q r x)
    (src : RootCodeSource L a z f n r x) :
    r ∈ a ∧ row C r x ∧ IsDescendant D q := by
  rcases src with ⟨_,s,k,kx⟩|⟨la,j,t,nj,sj,nt,k,kx⟩
  · have c : CodeChild L a f k r x := .inl ⟨s,kx⟩
    obtain ⟨ra,tx⟩ := codeChildTyped H lad tw (.inr rfl) cf c
    exact ⟨ra,tx,descendantChild hw hD (descendantRoot hD)
      ((domain q).mpr ⟨r,x,.inl ra,tx,rx⟩) ⟨a,f,r,x,k,pf,rx,c⟩⟩
  · have c : CodeChild L a f n j t := .inr ⟨la,nj,nt⟩
    obtain ⟨ja,ct⟩ := codeChildTyped H lad tw (.inr rfl) cf c
    obtain ⟨y,yt⟩ := pairExists H j t
    have dy := descendantChild hw hD (descendantRoot hD)
      ((domain y).mpr ⟨j,t,.inl ja,ct,yt⟩) ⟨a,f,j,t,n,pf,yt,c⟩
    have c' : CodeChild L j t k r x := .inl ⟨sj,kx⟩
    obtain ⟨rj,cx⟩ := codeChildTyped H lad tw (.inl ja) ct c'
    have ra := ha.1 j ja r rj
    exact ⟨ra,cx,descendantChild hw hD dy
      ((domain q).mpr ⟨r,x,.inl ra,cx,rx⟩) ⟨j,t,r,x,k,yt,rx,c'⟩⟩

end IU4102.Native
