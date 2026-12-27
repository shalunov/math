import IU611MartinAggregate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
open IU16410
noncomputable section
namespace IU611.Martin
universe u
open IU611.L
variable {M : Sets.{u}} [z : ZF M] {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}

/- If the Case I construction does not give separation, a fixed
inequivalent pair evades every local ordinal definition on a cone. -/
variable {u : M.obj}

def Blind (M : Sets.{u}) [ZF M] (c r u x y d : M.obj) :=
  Present M u x d ∧ Present M u y d ∧ ¬ Available M c r u x y d

def Failure (M : Sets.{u}) [ZF M] (c r u : M.obj) :=
  ∃ x y, M.mem x c ∧ M.mem y c ∧ ¬ M.atPair r x y ∧ Large M (Blind M c r u x y)

theorem alternative (ad : AD M) (dc : DCR M) (hc : Cantor M c) (r u : M.obj) :
    (∃ t v, Separates M c r t v ∧ RealImage M c t ∧
      ∀ θ, IsTheta M c θ → M.mem t θ) ∨ Failure M c r u := by
  by_cases bad : Failure M c r u
  · exact .inr bad
  have success : LocalSuccess M c r u := by
    intro x y hx hy ne
    rcases dichotomy (P:=Available M c r u x y) ad (by
      apply D.unary;unfold Available;repeat' first | apply splitD | foStep) with h|h
    · exact h
    exact (bad ⟨_,_,hx,hy,ne,(present hc hx u).meet ((present hc hy u).meet h)⟩).elim
  obtain ⟨_,hd⟩ := degreesExist M
  obtain ⟨_,_,_,_,_,k,_,_,_,w,sm,lt⟩ := chosenIndex ad dc hc hd r u
  obtain ⟨_,l⟩ := selectedSeparates ad hc hd k w.index success
  exact .inl ⟨_,_,l,sm,lt⟩

theorem noLocalTest (s : Seed M u d t) (b : Blind M c r u x y d)
    (a : (model s.2.1).obj)
    (h : @RelativeOD (model s.2.1) (modelZF s.2.1) ⟨u,s.param⟩ ⟨u,s.param⟩ a)
    (k : LocalInvariant M c r t ((inc s.2.1).up a)) :
    M.mem x ((inc s.2.1).up a) ↔ M.mem y ((inc s.2.1).up a) := by
  haveI : ZF (model s.2.1) := modelZF _
  obtain ⟨i,o,e⟩ := ordinalDecoding.mp h
  apply Classical.byContradiction
  intro n
  have l := (localAtIff s.2.1 ⟨u,s.param⟩ i a).mpr e
  exact b.2.2 ⟨_,_,⟨(inc s.2.1).ordinal o,_,s,l,k⟩,n⟩

/-- This is the Case I hypothesis about local OD sets. Its alternative
is not asserted to produce a reduction. -/
def CaseI (M : Sets.{u}) [ZF M] (c r u : M.obj) :=
  ∀ (v : Tape M) (t : M.obj) (s : Seed M u (IU823FO.degree v) t),
    ∀ x y, M.mem x c → M.mem y c → Inner M t x → Inner M t y → ¬ M.atPair r x y →
      ∃ a : (model s.2.1).obj,
        @RelativeOD (model s.2.1) (modelZF s.2.1) ⟨u,s.param⟩ ⟨u,s.param⟩ a ∧
        LocalInvariant M c r t ((inc s.2.1).up a) ∧
        M.mem x ((inc s.2.1).up a) ∧ ¬ M.mem y ((inc s.2.1).up a)

theorem caseI (ad : AD M) (dc : DCR M) (hc : Cantor M c) (h : CaseI M c r u) :
    ∃ t v, Separates M c r t v ∧ RealImage M c t ∧ ∀ θ, IsTheta M c θ → M.mem t θ := by
  apply (alternative ad dc hc r u).resolve_right
  rintro ⟨x,y,hx,hy,ne,k⟩
  obtain ⟨v,b⟩ := k.point
  obtain ⟨_,s⟩ := tcExists (M.pair u (IU823FO.degree v))
  obtain ⟨a,o,l,p,q⟩ := h v _ s x y hx hy (b.1 _ s) (b.2.1 _ s) ne
  exact q ((noLocalTest s b a o l).mp p)

theorem strengthen (ad : ADPlus M) (hc : Cantor M c) (h : Indistinguishable M c r)
    (u : M.obj) : Failure M c r u :=
  (alternative ad.ad ad.dc hc r u).resolve_left (fun ⟨_,_,k,_⟩ => h.1 ⟨_,_,k⟩)

theorem sameKernel (ad : ADPlus M) (hc : Cantor M c) (k : Kernel M c p r)
    (m : M.Map p c s) (o : M.Onto p c s) (hs : SubHC M s)
    (bad : ¬ Simultaneous M s) :
    (Indistinguishable M c r ∧ ∀ u, Failure M c r u) ∨ PatternException M c p r s :=
  (k.obstructions ad hc m o hs bad).imp_left fun h => ⟨h,strengthen ad hc h⟩

end IU611.Martin
