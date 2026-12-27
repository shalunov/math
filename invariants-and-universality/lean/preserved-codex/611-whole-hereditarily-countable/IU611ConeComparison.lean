import IU611OracleJoin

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

theorem labelTransport (s : Seed M u d a) (t : Seed M u e b) (eq : Inner M a = Inner M b)
    (h : Label M p u x d i) : Label M p u x e i := by
  obtain ⟨o,_,_,_,k,v,w,l⟩ := h
  obtain rfl := tcUnique s k
  exact ⟨o,_,_,_,t,(sameDefinition eq).mp v,w,l⟩

theorem chosenTransport (s : Seed M u d a) (t : Seed M u e b) (eq : Inner M a = Inner M b)
    (h : Chosen M p u x d i) : Chosen M p u x e i := by
  rcases h with ⟨h,l⟩|⟨n,rfl⟩
  · exact .inl ⟨labelTransport s t eq h,fun _ m e => l _ m (labelTransport t s eq.symm e)⟩
  exact .inr ⟨fun ⟨_,e⟩ => n ⟨_,labelTransport t s eq.symm e⟩,rfl⟩

theorem aheadTransport (s : Seed M u d a) (t : Seed M u e b) (eq : Inner M a = Inner M b)
    (h : Ahead M p u x y d) : Ahead M p u x y e := by
  obtain ⟨_,_,i,j,l⟩ := h
  exact ⟨_,_,chosenTransport s t eq i,chosenTransport s t eq j,l⟩

/-- A base for the constructibility cone is a subset of internal omega.
    The statement itself has no base or program parameter. -/
def Before (M : Sets.{u}) [ZF M] (p u x y : M.obj) :=
  ∃ w, M.sub w M.omega ∧ ∀ v a, M.sub v M.omega → Seed M u v a →
    Inner M a w → Ahead M p u x y v

theorem beforeIff (hu : Ordinals M u) :
    Before M p u x y ↔ Large M (Ahead M p u x y) := by
  constructor
  · rintro ⟨w,hw,h⟩
    refine ⟨⟨w,hw⟩,?_⟩
    intro o e
    obtain ⟨_,t⟩ := tcExists (M.pair u o.v)
    obtain ⟨_,s⟩ := tcExists (M.pair u (IU823FO.degree o))
    have l := degreeHierarchy hu s t
    apply aheadTransport t s l.symm
    apply h _ _ o.sub t
    rw [←l]
    exact lowerTape e s
  rintro ⟨o,k⟩
  refine ⟨_,o.sub,?_⟩
  intro v a hv s h
  let j : Tape M := ⟨v,hv⟩
  obtain ⟨_,t⟩ := tcExists (M.pair u (IU823FO.degree (IU823FO.join o j)))
  exact aheadTransport t s (joinedHierarchy (v':=j) hu s h t).symm
    (k _ (IU823FO.join_l o j))

end IU611.Fusion
