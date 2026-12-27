import IU4102TreeLimit
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}

def PriorAligned (E J J' U i : V) : Prop :=
  ∀ r, r ∈ i → ∀ k l, rel U r k l → SameNode E J J' r k l

variable (dgm : ReadDiagrams w a L W P A G K M C E Q X B D D' J J')
include dgm

theorem ReadDiagrams.alignedParents (per : TreeAction w a L W U)
    (ji : succ j i) (kl : rel U i k l) (prev : PriorAligned E J J' U i) :
    ParentMeets w a L W E J J' i k l := by
  have h := dgm.bank
  have ia := (per.types kl).1
  obtain ⟨p,ip⟩ := total h.layout.parents (show i ∈ a ∧ ∃ r, succ r i from ⟨ia,j,ji⟩)
  have rank (t r m : V) (tm : PhysicalParent w a L W i t r m) : r ∈ i ∧ m ∈ w := by
    have ty := (h.layout.plan i j p ip ji).typed t r m ((h.parents i p t r m ip).mpr tm)
    exact ⟨(ji r).mpr ty.2.1,ty.2.2⟩
  by_cases par : ∃ r m, PhysicalParent w a L W i k r m
  · obtain ⟨r,m,km⟩ := par
    obtain ⟨ri,mw⟩ := rank k r m km
    obtain ⟨n,mn⟩ := per.defined (dgm.height.1 i ia r ri) mw
    exact .inr ⟨r,m,n,km,(per.parent i r k l m n kl mn).mp km,prev r ri m n mn⟩
  refine .inl ⟨par,?_⟩
  rintro ⟨r,n,ln⟩
  obtain ⟨ri,nw⟩ := rank l r n ln
  obtain ⟨m,mn⟩ := per.ontoAt (dgm.height.1 i ia r ri) nw
  exact par ⟨r,m,(per.parent i r k l m n kl mn).mpr ln⟩

theorem ReadDiagrams.alignedStep (H : ZF V) (per : TreeAction w a L W U)
    (move : MovedDiagram w a L W U D D') (prev : PriorAligned E J J' U i)
    (kl : rel U i k l) : SameNode E J J' i k l := by
  obtain ⟨ia,kw,lw⟩ := per.types kl
  obtain ⟨f,df⟩ := total dgm.lraw.family ia
  obtain ⟨g,dg⟩ := total dgm.swap.lraw.family ia
  have gf := dgm.lraw.roster df
  have gg := dgm.swap.lraw.roster dg
  obtain ⟨x,kx⟩ := total gf kw
  obtain ⟨y,ly⟩ := total gg lw
  have cell := (move.rank dgm.lraw df dg).entry per.toSlotBank gf kl kx ly
  rcases cell with ⟨zi,eq⟩|⟨j,ji,mask⟩|⟨li,path⟩
  · exact (dgm.zero H zi df dg kx ly).mpr eq.symm
  · refine (dgm.successor H ji df dg kx ly).mpr
      ⟨?_,?_,dgm.alignedParents per ji kl prev⟩
    · intro m mx
      obtain ⟨n,mn⟩ := per.defined (dgm.height.1 i ia j (succMem ji))
        ((typed gf kx).2.2.1 j ji m mx)
      exact ⟨n,(per.maskRead mask mn).mp mx,prev j (succMem ji) m n mn⟩
    · intro n ny
      obtain ⟨m,mx,mn⟩ := (mask n).mp ny
      exact ⟨m,mx,dgm.symm H (prev j (succMem ji) m n mn)⟩
  · have carry := (per.pathExact H dgm.trees ia li ((typed gf kx).2.2.2 li)
      ((typed gg ly).2.2.2 li)).mp path
    apply (dgm.limit H li df dg kx ly).mpr
    intro n r m b pm qb
    have pm' := pm
    obtain ⟨_,_,nr,_⟩ := pm'
    exact prev r (ladderRankBelow dgm.ladders nr) m b (carry n r m b pm qb)

theorem ReadDiagrams.allAligned (H : ZF V) (per : TreeAction w a L W U)
    (move : MovedDiagram w a L W U D D') (kl : rel U i k l) : SameNode E J J' i k l := by
  obtain ⟨bad,read⟩ := sep H a (fun t => ∃ x y, rel U t x y ∧ ¬ SameNode E J J' t x y)
    (ex (ex (both (relF 3 2 1 0) (.imp (sameNodeF 4 5 6 2 1 0) .bot))))
    (push U (push E (push J (fun _ => J'))))
    (by intro; simp only [exS,andS,sat,relS,sameNodeS,push,Not])
  apply Classical.byContradiction
  intro hn
  obtain ⟨t,tb,minimal⟩ := H.2.1 bad (fun empty =>
    empty i ((read i).mpr ⟨(per.types kl).1,k,l,kl,hn⟩))
  obtain ⟨_,x,y,xy,no⟩ := (read t).mp tb
  apply no
  refine dgm.alignedStep H per move ?_ xy
  intro r rt m n mn
  exact Classical.byContradiction fun fail =>
    minimal r rt ((read r).mpr ⟨(per.types mn).1,m,n,mn,fail⟩)


end IU4102.Native
