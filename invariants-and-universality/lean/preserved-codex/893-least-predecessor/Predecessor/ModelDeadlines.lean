import Predecessor.ModelRectangle

/-! The order of choices in the positive-section argument. A small
unrestricted reverse mass is used to find witnesses only. The finite
event E depends on the selected length and deadline. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal.Shifted (AE NearFull dense_cylinder random_ae)
open FirstJump.Prescribed.Internal (OneGeneric)
noncomputable section
namespace LeastPred.Internal
open Classical Computes
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A G R Z X Y : Real M} {i j k e w : N M}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4800

open RR.Internal.Reading RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Internal.Shifted (hundred two)
open FirstJump.Internal.Estimates (compact_union)
variable {P T : Real M → Prop} {m n a b t : N M}


variable {Q : N M → Real M → Real M → Prop}
  {W : N M → N M → Real M → Real M → Prop}
  {E : N M → N M → N M → Real M → Real M → Prop}

/-- Fix the length before the time. All hypotheses concern single
runs or single samples. The choices are constant on a near-full section
of the original cylinder. -/
theorem deadlines (ad : AD M) (p : NearFull (failure A G e) w)
    (q : EventD Q) (d : ∀ a, EventD (W a))
    (vanish : ∀ v z, ¬TLe G (join A v) → ∃ i, ∀ a, i ≤ a → Q a v z)
    (writes : ∀ a v z, Runs (hi (hi e)) (input A v z) G →
      ∃ h, ∀ t, h ≤ t → W a t v z) :
    ∃ a h, NearFull (fun r => failure A G e r ∧ along A G e Q a r ∧
      along A G e (W a) h r) w := by
  have f : Region M (failure A G e) := fun x => failureD A G (Num.const e) x
  obtain ⟨a,g⟩ := uniform_tail ad f p (alongD A G e q)
    (fun _ r => vanish _ _ (failure_outputs r).2.2.2.2)
  have y : NearFull (fun r => failure A G e r ∧ along A G e Q a r) w := by
    obtain ⟨U,k,b,l⟩ := g
    exact ⟨U,k,fun x s t => ⟨(b x s t).1,(b x s t).2 a (refl _)⟩,l⟩
  obtain ⟨h,U,k,b,l⟩ := uniform_tail ad
    (fun x => (f x).and (alongD A G e q (Num.const a) x)) y (alongD A G e (d a))
    (fun _ r => writes a _ _ (failure_outputs r.1).2.2.1)
  exact ⟨a,h,U,k,fun x s t =>
    ⟨(b x s t).1.1,(b x s t).1.2,(b x s t).2 h (refl _)⟩,l⟩

/-- A successful rectangle below an arbitrary address of G. The word
for the reverse prefix and the address both extend to the generic
cylinder used here. A search may commit a different successful cylinder. -/
theorem address_rectangle (ad : AD M) (p : NearFull (failure A G e) w)
    (q : EventD Q) (d : ∀ a, EventD (W a))
    (vanish : ∀ v z, ¬TLe G (join A v) → ∃ i, ∀ a, i ≤ a → Q a v z)
    (writes : ∀ a v z, Runs (hi (hi e)) (input A v z) G →
      ∃ h, ∀ t, h ≤ t → W a t v z)
    (c : ∀ a h, EventD (E a h))
    (u : ∀ a h i j, i ≤ j → ∀ X Y, E a h i X Y → E a h j X Y)
    (finite : ∀ a h r v z, Runs (lo e) (input A G r) v →
      Runs (lo (hi e)) (input A G r) z → Q a v z → W a h v z →
      ∃ i, interiorAt (E a h) G i r)
    (addr : InCyl G t) :
    ∃ a h n T, lo w ≤ n ∧ Region M T ∧ Local n T ∧
      (∀ r, T r → InCyl r w) ∧ Fraction w n T ∧
      ∀ X, InCyl X (Cyl G n) → InCyl X t ∧ InCyl X (Cyl G a) ∧
        ∀ Y, T Y → E a h n X Y := by
  obtain ⟨a,h,s⟩ := deadlines ad p q d vanish writes
  obtain ⟨n,T,l,y,b,v,r,z,f⟩ := rectangle ad
    (fun x => (failureD A G (Num.const e) x).and
      ((alongD A G e q (Num.const a) x).and (alongD A G e (d a) (Num.const h) x))) s
    (c a h) (u a h) (G:=G)
    (fun x z => finite a h x _ _ (failure_outputs z.1).1
      (failure_outputs z.1).2.1 z.2.1 z.2.2) (plus (lo t) a)
  refine ⟨a,h,n,T,y,b,v,r,z,?_⟩
  intro X g
  have step := agreeCyl g
  refine ⟨addr.transfer (step.mono (ll (leP _ _) l)),(own G a).transfer ?_,fun Y => f X Y g⟩
  rw [Cyl,lo_tab]
  exact step.mono (ll (leQ _ _) l)

end LeastPred.Internal
