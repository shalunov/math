import IU611RootOrder

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

theorem rootWellOrder (ad : ADPlus M) (hc : Cantor M c) (mp : GraphOn M p c)
    (small : RealImage M c t)
    (cov : ∀ y, M.mem y t → Large M (fun d => ∃ i, RootLabel M p q u v w h y d i))
    (sq : Square M r t) (e : ∀ x y, M.mem x t → M.mem y t →
      (M.atPair r x y ↔ Earlier M p q u v w h x y)) : WellOrder M r t := by
  obtain ⟨d,hd⟩ := degreesExist M
  have rk := rootRankingExists p q u v w h d
  refine ⟨sq,?_,?_,?_,?_⟩
  · intro x mx g
    obtain ⟨_,a⟩ := rk x
    exact belowIrrefl hd a.rep ((rootAheadIff hd a a).mp ((e _ _ mx mx).mp g))
  · intro x y z mx my mz l m
    obtain ⟨_,a⟩ := rk x
    obtain ⟨_,b⟩ := rk y
    obtain ⟨_,g⟩ := rk z
    exact (e _ _ mx mz).mpr ((rootAheadIff hd a g).mpr (Below.trans hd a.rep b.rep g.rep
      ((rootAheadIff hd a b).mp ((e _ _ mx my).mp l))
      ((rootAheadIff hd b g).mp ((e _ _ my mz).mp m))))
  · intro x y mx my
    obtain ⟨_,a⟩ := rk x
    obtain ⟨_,b⟩ := rk y
    rcases Martin.compare ad.ad hd a.rep b.rep with l|l|l
    · exact .inl (rootRankEqual mp a b (cov _ mx) (cov _ my) l)
    · exact .inr (.inl ((e _ _ mx my).mpr ((rootAheadIff hd a b).mpr l)))
    exact .inr (.inr ((e _ _ my mx).mpr ((rootAheadIff hd b a).mpr l)))
  intro b sub ne
  obtain ⟨x,mx,l⟩ := rootMinimum ad hc p q u v w h (small.sub sub) ne
  exact ⟨_,mx,fun _ my g => l _ my ((e _ _ (sub _ my) (sub _ mx)).mp g)⟩

theorem rootAssignment (a0 : DoubleCode M c r k u v w) (mq : GraphOn M q c)
    (mp : GraphOn M p c) (eq : Kernel M c q r) (ep : Kernel M c p k)
    (hs : SubHC M s)
    (onto : ∀ h, M.mem h s → ∀ t, TC M h t → ∀ y, M.mem y t →
      ∃ x, M.mem x c ∧ M.app q x = h ∧ M.app p x = y) :
    Simultaneous M s := by
  let P := RootOrder M p q u v w
  have ex (h) (_ : M.mem h s) : ∃ r, P h r ∧ ∀ b, P h b → b = r := by
    obtain ⟨t,tc⟩ := tcExists h
    obtain ⟨r,sq,e⟩ := binarySet (P:=Earlier M p q u v w h) t
      (by apply L.D.binary;apply earlierD <;> repeat' foStep)
    have l : P h r := ⟨_,tc,sq,e⟩
    exact ⟨_,l,fun _ m => rootOrderUnique m l⟩
  obtain ⟨f,g,b⟩ := buildGraph s (R:=P)
    (by unfold P RootOrder Square;repeat' first | apply earlierD | foStep) ex
  refine ⟨_,g,?_⟩
  intro h mh
  obtain ⟨t,tc,sq,e⟩ := b _ mh
  obtain ⟨_,u,sm⟩ := hs _ mh
  obtain rfl := tcUnique tc u
  have small : Small M t := atMostTrans sm (omegaSmall M)
  refine ⟨_,tc,rootWellOrder a0.ad a0.hc mp (small.real a0.hc) ?_ sq e⟩
  intro y my
  obtain ⟨x,mx,hx,yx⟩ := onto _ mh _ tc _ my
  have l := rootCoverage a0 mq mp eq ep mx
  rw [hx,yx] at l
  exact l

end IU611.Fusion
