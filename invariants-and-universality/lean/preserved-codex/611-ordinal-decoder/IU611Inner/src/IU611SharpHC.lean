import IU611Kernel

/-! The shared internal universe for §6.1.1. The endpoint below proves
the inner-model passage with no transition assumption. It does not
assert the still outstanding implication (1) ⇒ (2). -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

open IU16410
namespace IU611.L
universe u
variable {M N : Sets.{u}} [zm : ZF M] [zn : ZF N]
variable (j : Inclusion N M)
variable {a b c d r f i x y t s : N.obj}

variable {j} {q w : N.obj}

theorem Shared.power (h : Shared j c) : j.up (N.power c) = M.power (j.up c) := by
  apply zm.ext
  intro u
  rw [zm.power_spec,j.members]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact j.sub.mpr ((zn.power_spec ..).mp hv)
  intro sub
  obtain ⟨v,rfl⟩ := h.full _ sub
  exact ⟨_,(zn.power_spec ..).mpr (j.sub.mp sub),rfl⟩

theorem Shared.first (h : Shared j c) : j.up N.omegaOne = M.omegaOne := by
  apply zm.ext
  intro y
  rw [zm.omegaOne_spec,j.members]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨o,k⟩ := (zn.omegaOne_spec _).mp hi
    exact ⟨j.ordinal o,j.omega ▸ j.atMostUp k⟩
  rintro ⟨oy,small⟩
  have hcy : HC M y := by
    obtain ⟨t,ht⟩ := tcInside (succOrdinal oy).1
      (show M.mem y (M.succ y) from succMem.mpr (.inr rfl))
    exact ⟨_,ht,atMostTrans (subsetInj (ht.2.2 _ (succMem.mpr (.inr rfl))
      (succOrdinal oy).1)) (countableSucc small)⟩
  obtain ⟨i,oi,rfl⟩ := h.ordinals _ oy
  obtain ⟨x,⟨t,ht,k⟩,eq⟩ := hcDown j h.naturals hcy
  obtain rfl := j.injective eq
  exact ⟨_,(zn.omegaOne_spec _).mpr ⟨oi,atMostTrans (subsetInj (ht.2.1 _ ht.1)) k⟩,rfl⟩

theorem Shared.sharpHC (h : Shared j c) :
    ∃ b, AllHC N b ∧ AllHC M (j.up b) ∧ j.Full b ∧
      ∀ R, Square M R (j.up b) → ∃ r, Square N r b ∧ j.up r = R := by
  obtain ⟨b,hb,p⟩ := allHCExists h.cantor
  refine ⟨_,hb,allHCUp j h.naturals hb,imageFull j p h.full,fun R sq => ?_⟩
  obtain ⟨r,rfl⟩ := h.relation p p sq
  exact ⟨_,squareDown j sq,rfl⟩

theorem Shared.problem (h : Shared j c) (hq : Quotient N c q) {S : M.obj}
    (hs : SubHC M S) (ne : ¬ M.AtMost (j.up q) S) :
    ∃ s, j.up s = S ∧ SubHC N s ∧ ¬ N.AtMost q s ∧
      (Simultaneous N s → Simultaneous M S) ∧
      (Simultaneous M S ∨ ∃ p r, N.Map p c s ∧ N.Onto p c s ∧
        Kernel N c p r ∧ EquivalenceOn N c r ∧ ¬ Reduction N c r) := by
  obtain ⟨s,k,rfl⟩ := h.family hs
  have notInj := j.noInjectionDown h.cantor hq (j.quotientUp h.cantor hq) ne
  refine ⟨s,rfl,k,notInj,j.assignmentUp h.cantor h.same k,?_⟩
  by_cases e : s = N.empty
  · left
    rw [e,j.empty]
    exact ⟨M.empty,graph (mapEmpty M M.empty),fun _ z => (zm.empty_spec _ z).elim⟩
  obtain ⟨p,hp,o⟩ := printedSurjection h.cantor k e
  obtain ⟨r,hr⟩ := kernelExists hp
  exact .inr ⟨_,_,hp,o,hr,hr.equiv,hr.noReduction h.cantor hq hp notInj⟩

/-- A single verified canonical construction. The membership structure
on the right is literally the subtype of objects appearing at some
internal stage of the hierarchy based at tc({P(C)}). -/
theorem sharpHC (ad : ADPlus M) {C : M.obj} (hc : Cantor M C) :
    ∃ T, ∃ ht : TC M (M.power C) T,
      let L := model ht.2.1
      let k := inc ht.2.1
      ZF L ∧ ADPlus L ∧ Formula.holds L.mem (F.params L) F.positiveDeterminacy ∧
      ∃ c, k.up c = C ∧ Shared k c ∧ k.up (L.power c) = M.power C ∧
        k.up L.omegaOne = M.omegaOne ∧
        (∃ θ, IsTheta L c θ ∧ IsTheta M C (k.up θ)) ∧
        (∃ b, AllHC L b ∧ AllHC M (k.up b) ∧ k.Full b ∧
          ∀ R, Square M R (k.up b) → ∃ r, Square L r b ∧ k.up r = R) ∧
        ∃ q, Quotient L c q ∧ Quotient M C (k.up q) ∧
          (∀ δ, L.Ordinal δ → ¬ L.AtMost q (L.power δ)) ∧
          ∀ S, SubHC M S → ¬ M.AtMost (k.up q) S →
            ∃ s, k.up s = S ∧ SubHC L s ∧ ¬ L.AtMost q s ∧
              (Simultaneous L s → Simultaneous M S) ∧
              (Simultaneous M S ∨ ∃ p r, L.Map p c s ∧ L.Onto p c s ∧
                Kernel L c p r ∧ EquivalenceOn L c r ∧ ¬ Reduction L c r) := by
  obtain ⟨T,ht⟩ := cantorTC hc
  let L := model ht.2.1
  let k := inc ht.2.1
  haveI : ZF L := modelZF ht.2.1
  obtain ⟨c,h,eq⟩ := canonical hc ht
  have adL := h.positive ad
  obtain ⟨u,q,_,hu,hq,_⟩ := setsExist L
  have he := ZF.ext u c (fun x => (hu x).trans (h.cantor x).symm)
  subst u
  refine ⟨_,ht,modelZF ht.2.1,adL,(F.adPlusH L).mpr adL,_,eq,h,
    h.power.trans (congrArg M.power eq),h.first,?_,h.sharpHC,_,hq,?_,
    fun _ od => noInjectionPower adL.ad h.cantor hq od,fun _ hs ne => h.problem hq hs ne⟩
  · obtain ⟨v,θ,hv,hθ,_⟩ := ad.ordinal
    have ev := zm.ext v (k.up c) (fun x => (hv x).trans (h.same x).symm)
    rw [ev] at hθ
    obtain ⟨d,hd,rfl⟩ := h.theta hθ
    exact ⟨_,hd,Eq.mp (congrArg (fun c₀ => IsTheta M c₀ (k.up d)) eq) hθ⟩
  exact Eq.mp (congrArg (fun c₀ => Quotient M c₀ (k.up q)) eq) (k.quotientUp h.cantor hq)

end IU611.L
