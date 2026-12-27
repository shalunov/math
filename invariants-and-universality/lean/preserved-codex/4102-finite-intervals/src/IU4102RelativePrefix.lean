import IU4102RelativeStep
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def RelativePrefix (Z R C E i b : V) : Prop :=
  ∃ f, graph f (el Z) (row C b) ∧
    ∀ D U x y, val f D x → val f U y → (meet R i D U ↔ rel E b x y)

def relativePrefixF (Z R C E i b : Nat) : F :=
  ex <| both (rankedRosterF (Z+1) (C+1) (b+1) 0) <| .all <| .all <| .all <| .all <|
    .imp (valF 4 3 1) <| .imp (valF 4 2 0) <|
    iffF (meetF (R+5) (i+5) 3 2) (relF (E+5) (b+5) 1 0)

theorem relativePrefixS (s : Nat → V) (Z R C E i b : Nat) :
    sat (relativePrefixF Z R C E i b) s ↔ RelativePrefix (s Z) (s R) (s C) (s E) (s i) (s b) := by
  simp only [relativePrefixF,RelativePrefix,exS,andS,rankedRosterS,RankedRoster,sat,valS,iffS,meetS,relS,push]

theorem FixedDiagram.extendPrefix (H : ZF V)
    {w a L C E Q W P A G K M X B F' R Y q O Z i j b d : V}
    (h : FixedDiagram w a L C E Q W P A G K M X B F' R Y q O)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (ja : j ∈ a) (ji : succ j i) (da : le d a) (bd : succ b d) (zx : sub Z X)
    (prev : RelativePrefix Z R C E j b) (atj : AlignedAt w Z C B E j b) :
    RelativePrefix Z R C E i d := by
  obtain ⟨f,gf,ef⟩ := prev
  obtain ⟨m,gm,em⟩ := atj
  have ba : le b a := .inl (subOfLe ha da b (succMem bd))
  obtain ⟨g,bg⟩ := total h.first ba
  obtain ⟨s,bs⟩ := total h.second ba
  have tag := h.tags b g s bg bs
  let item := fun D y => ∃ r x, val m D r ∧ val f D x ∧ TaggedRow w C b g s w r x y
  obtain ⟨l,gl,el'⟩ := codedGraph (A := el Z) (T := row C d) H ⟨Z,fun _ => Iff.rfl⟩ item
    (ex (ex (both (valF 4 3 1) (both (valF 5 3 0) (taggedRowF 6 7 8 9 10 6 1 0 2)))))
    (push m (push f (push w (push C (push b (push g fun _ => s))))))
    (by intros; simp only [item,exS,andS,valS,taggedRowS,push]) (by
      intro D dz
      obtain ⟨r,dr⟩ := total gm dz
      obtain ⟨x,dx⟩ := total gf dz
      obtain ⟨y,cy,e⟩ := taggedRowExists H hw tw da bd tag (typed gm dr).2 (typed gf dx).2 w
      refine ⟨y,cy,fun z => ⟨?_,fun p => ⟨r,x,dr,dx,(e z).mpr p⟩⟩⟩
      rintro ⟨r',x',dr',dx',p⟩
      exact (e z).mp ((unique gm dr' dr) ▸ (unique gf dx' dx) ▸ p))
  refine ⟨l,gl,?_⟩
  intro D U x y dx uy
  obtain ⟨dz,r,v,dr,dv,tx⟩ := (el' D x).mp dx
  obtain ⟨uz,t,p,ut,up,ty⟩ := (el' U y).mp uy
  obtain ⟨J,dj⟩ := total h.family (zx D dz)
  obtain ⟨T,uT⟩ := total h.family (zx U uz)
  obtain ⟨a₀,jf⟩ := total ((h.eval D J).mp dj).2.1 ja
  obtain ⟨a₁,tg⟩ := total ((h.eval U T).mp uT).2.1 ja
  have ga := h.toFixedBank.typedAt dj jf
  have ga' := h.toFixedBank.typedAt uT tg
  have eq := taggedRowExact H hw ha lad tw da bd tag (fun _ e => e) (fun _ e => e)
    (typed gm dr).2 (typed gm ut).2 tx ty
  have l' := (fullSelectedMatch ga ga').symm.trans (alignedMask ga ga' gm em dj uT jf tg dr ut)
  have r' := (fullSelectedMatch ga' ga).symm.trans (alignedMask ga' ga gm em uT dj tg jf ut dr)
  have last := h.cutRead ja dj uT jf tg
  have earlier := ef D U v p dv up
  refine Iff.trans ?_ ((and_congr l' (and_congr r' earlier)).trans eq.symm)
  constructor
  · intro m'
    have pair' := last.mp (m' j (succMem ji))
    exact ⟨pair'.1,pair'.2,fun k kj => m' k ((ji k).mpr (.inl kj))⟩
  · rintro ⟨a',b',p'⟩ k ki
    exact ((ji k).mp ki).elim (p' k) (fun e => e.symm ▸ last.mpr ⟨a',b'⟩)

end IU4102.Native
