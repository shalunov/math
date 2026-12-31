import MartinLR.Transfer.GraphLimit

/-! Compactness for nonnested finite graphs. A prefix of an output
relation may change later on previously unassigned rows. The closed
sets used for compactness contain all sufficiently late counterexamples
at each finite resolution. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 330000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy

namespace Register
variable {K : Real M} {U W : N M → Prop} {i j r k l m n h y : N M} {f b g o : Fn M}

open CDF.Kernel
variable {T T' Y R X Z : Real M} {I J : Γ → N M} {X' Y' : Γ → Real M}

variable {a b' u q t : N M} {P Q : Fn M} {W' : N M → Fn M}
  {F : Real M → N M}
open Mesh
variable {G : Real M → N M} {d θ μ s s' t' : N M} {L L' : Real M → Real M → Prop}
  {c : Coins r} {D E : Γ → N M}
variable {B B' R' O : Real M}
open BitOrder

namespace Sequence
variable {scale : Fn M} {V : N M → Move M} {J : Real M → N M → Move M}
open Move

variable {P' Q' : Real M → Prop}

theorem finite_forcing (s : Stable K scale J) (v : RelD (Section K scale J))
    (p : Region M P') (a : Local k P') (q : Region M Q') (b : Local k Q')
    (forced : ∀ X Y, Whole K scale J X Y → Q' Y → P' X) :
    ∃ n, ∀ X Y, Section K scale J n X Y → Q' Y → P' X := by
  apply Classical.byContradiction
  intro no
  let U := fun (m : N M) (Z : Real M) => ∃ n R B, m≤n ∧ Agree Z (join R B) m ∧
    Section K scale J n R B ∧ Q' B ∧ ¬P' R
  have d : ChoiceDef M U := by
    intro Γ A I Z i z
    apply IU823FO.D.exN
    apply IU823FO.D.exR
    apply IU823FO.D.exR
    let n := Num.norm (IU823FO.V.last A)
    let x := RV.view (IU823FO.V.last A.up)
    let y := RV.view (IU823FO.V.last A.up.up)
    exact (i.up.up.up.le n.up.up).and ((agreeD z.up.up.up (x.up.join y) i.up.up.up).and
      ((v n.up.up x.up y).and ((q y).and (p x.up).neg)))
  have l (m) : Local m (U m) := by
    rintro X Y e ⟨n,R,B,u,h,t⟩
    exact ⟨n,R,B,u,fun _ j => (e _ j).symm.trans (h _ j),t⟩
  have g (i j) (m : i≤j) (X) (x : U j X) : U i X := by
    obtain ⟨n,R,B,u,h,t⟩ := x
    exact ⟨n,R,B,ll m u,h.mono m,t⟩
  have y (m) : ∃ Z, U m Z := by
    apply Classical.byContradiction
    intro h
    exact no ⟨m,fun R B u e => Classical.byContradiction
      (fun w => h ⟨join R B,m,R,B,refl _,fun _ _ => rfl,u,e,w⟩)⟩
  obtain ⟨Z,w⟩ := CDF.Steps.compact d l g y
  have t : Nearby K scale J (evenPart Z) (oddPart Z) := by
    intro m
    obtain ⟨n,R,B,u,h,t,_⟩ := w (ev m)
    obtain ⟨x,y⟩ := split_agree h
    rw [even_join] at x
    rw [odd_join] at y
    exact ⟨n,R,B,ll (leP _ _) u,x,y,t⟩
  obtain ⟨n,R,B,u,h,_,r,f⟩ := w (ev k)
  obtain ⟨x,y⟩ := split_agree h
  rw [even_join] at x
  rw [odd_join] at y
  exact f (a _ _ x (forced _ _ (limit s t) (b _ _ (fun _ j => (y _ j).symm) r)))

structure Series (K : Real M) (scale : Fn M) (J : Real M → N M → Move M) : Prop where
  dependent : FirstRow J
  stable : Stable K scale J
  factor : Inside scale
  large : ∀ q, q+2≤4*scale q
  data : ∀ n, ∃ m, ∀ R, FiniteData K scale (J R) n m
  formula : RelD (Section K scale J)

open RR.Internal.Rounding
theorem cost (v : Full K) (s : Series K scale J) : Inverse.Cost (Whole K scale J) 1 := by
  intro k P Q p a q b f
  obtain ⟨n,h⟩ := finite_forcing s.stable s.formula p a q b f
  obtain ⟨m,d⟩ := s.data n
  have u := bound v s.dependent s.factor s.large d p a q b h
  rw [square,Limit.mul_bridge,show (1:N M)=S 0 from rfl,stretch_s,stretch_zero,←times_pow,
    Limit.mul_bridge,plus_eq]
  exact ll u (.inl (by grind))

theorem preimage (v : Full K) (s : Series K scale J)
    (u : PathClass O (fun w => Whole K scale J (evenPart w) (oddPart w)))
    (p : MartinLof O Y) : ∃ X, Whole K scale J X Y ∧ MartinLof O X :=
  Inverse.random_preimage u (cost v s) p

end Sequence
end Register
end MartinLR.Transfer
