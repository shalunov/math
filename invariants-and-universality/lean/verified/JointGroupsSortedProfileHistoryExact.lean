module
public import JointGroupsSortedProfilesExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

structure ProfileWindows (P : SortedOperationSignature.{u}) where
  allowed : P.sorts → ℕ → Prop
  start : ∀ s, allowed s 0
  next : ∀ f n, allowed (P.output f) n → ∀ i, allowed (P.input f i) (n+1)

abbrev ProfileTime {P : SortedOperationSignature.{u}} (W : ProfileWindows P) (s : P.sorts) :=
  {n : ℕ // W.allowed s n}
abbrev ProfileJobs {P : SortedOperationSignature.{u}} (W : ProfileWindows P) :=
  Σ f : P.Sym, ProfileTime W (P.output f)
abbrev ProfileSchedule {P : SortedOperationSignature.{u}} (W : ProfileWindows P) (q : Cardinal.{u}) :=
  ProfileJobs W → Slot q

section History
variable {P : SortedOperationSignature.{u}} {a b q : Cardinal.{u}}
variable (D : SortedProfileDecoders P a b q) (hb : ℵ₀ ≤ b)
variable (hProf : Cardinal.mk (StageProfile P b) ≤ b) (hab : a ≤ b) (A : SortedSetCode P a)

def initialProfile : GuestProfile A (b:=b) :=
  fun _ x => (toOrdinalSlots ((Cardinal.mk_ord_toType a).trans_le hab) x.val,fun _ => zeroSlot hb)

def guestProfileHistory : ℕ → GuestProfile A (b:=b)
  | 0 => initialProfile hb hab A
  | n+1 => (profileRound D hb hProf A (guestProfileHistory n)).next

def guestProfileSchedule (W : ProfileWindows P) : ProfileSchedule W q :=
  fun z => (profileRound D hb hProf A (guestProfileHistory D hb hProf hab A z.2.val)).choices z.1

variable (W : ProfileWindows P)

abbrev WindowedProfile (s : P.sorts) := ProfileTime W s → StageProfile P b

include hb hProf in
theorem windowedProfile_card (hpow : b ^ ℵ₀ = b) (s : P.sorts) :
    Cardinal.mk (WindowedProfile (b:=b) W s) ≤ b := by
  let e (x : WindowedProfile (b:=b) W s) (n : ℕ) : Slot b :=
    if h : W.allowed s n then toOrdinalSlots hProf (x ⟨n,h⟩) else zeroSlot hb
  have he : Function.Injective e := by
    intro x y h
    funext ⟨n,hn⟩
    apply (toOrdinalSlots hProf).injective
    simpa only [e,dite_eq_left hn] using congrFun h n
  apply (Cardinal.mk_le_of_injective he).trans
  rw [Cardinal.mk_arrow,Cardinal.lift_uzero,Cardinal.mk_ord_toType,Cardinal.mk_nat,Cardinal.lift_aleph0]
  exact hpow.le

def windowedProfileOp (σ : ProfileSchedule W q) (f : P.Sym)
    (x : ∀ i, WindowedProfile (b:=b) W (P.input f i)) : WindowedProfile (b:=b) W (P.output f) :=
  fun n => decodedProfile D hb hProf f (σ ⟨f,n⟩)
    (fun i => (x i ⟨n.val+1,W.next f n.val n.property i⟩).2 ⟨f,i⟩)

def windowedProfileHost (hpow : b ^ ℵ₀ = b) (σ : ProfileSchedule W q) : SortedSetCode P b :=
  normalizedSortedSet (WindowedProfile (b:=b) W) (fun _ => ⟨fun _ => blankStageProfile P hb⟩)
    (windowedProfile_card hb hProf W hpow) (windowedProfileOp D hb hProf W σ)

def windowedGuestEmbedding (s : P.sorts) : A.carrier s ↪ WindowedProfile (b:=b) W s :=
  ⟨fun x n => guestProfileHistory D hb hProf hab A n.val s x,fun x y h => by
    have h0 := congrArg Prod.fst (congrFun h ⟨0,W.start s⟩)
    exact Subtype.ext ((toOrdinalSlots ((Cardinal.mk_ord_toType a).trans_le hab)).injective h0)⟩

theorem guestProfileHistory_recovers (hpow : b ^ ℵ₀ = b) :
    SortedSetReceives A (windowedProfileHost D hb hProf W hpow (guestProfileSchedule D hb hProf hab A W)) := by
  apply into_normalizedSortedSet A _ _ _ _ (windowedGuestEmbedding D hb hProf hab A W)
  intro f x
  funext n
  exact (profileRound D hb hProf A (guestProfileHistory D hb hProf hab A n.val)).sound f x
end History

theorem profile_schedule_cover {P : SortedOperationSignature.{u}} {a b q p : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hpow : b ^ ℵ₀ = b)
    (hProf : Cardinal.mk (StageProfile P b) ≤ b) (D : SortedProfileDecoders P a b q)
    (W : ProfileWindows P) (ht : Cardinal.mk (ProfileSchedule W q) ≤ p) :
    SortedSetCover P a b p := by
  let F (σ : ProfileSchedule W q) := windowedProfileHost D (ha.trans hab) hProf W hpow σ
  refine ⟨Set.range F,Cardinal.mk_range_le.trans ht,fun A => ?_⟩
  let σ := guestProfileSchedule D (ha.trans hab) hProf hab A W
  exact ⟨F σ,⟨σ,rfl⟩,guestProfileHistory_recovers D (ha.trans hab) hProf hab A W hpow⟩

#print axioms guestProfileHistory_recovers
#print axioms profile_schedule_cover
end
end IU.Root.Ch17.JointGroups
