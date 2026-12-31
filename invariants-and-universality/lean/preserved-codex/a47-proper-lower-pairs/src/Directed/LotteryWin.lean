import Directed.AdaptiveLottery
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

open Reading Predictor
variable {σ : Real M → Real M} {D₀ : FullClass M}
variable {K G₀ I I₀ : M.obj} {v v₀ : Γ → M.obj}

namespace Game
variable {a₀ b₀ : Γ → Fn M} {r : Γ → N M}

def covered (q : Fn M) (y : Real M) := ∃ k, ∀ i, k < i → panel (q i) y

theorem coveredDef (a : FnV A a₀) (b : RV A x) :
    D A (fun z => covered (a₀ z) (x z)) := by
  apply D.exN
  apply D.allN
  let i := Num.norm (V.last A.up)
  exact ((Num.norm (V.last A)).up.lt i).imp (panelD (a.up.up.call i) b.up.up)

theorem sampling (ad : AD M) (h : Inside f) (p : ∀ X i, legal i (ask f X i))
    (t : tested D₀) : AE (fun x => D₀ (covered (answer f x))) := by
  apply t (fun x => covered (answer f x)) (fun x y => coveredDef (answerD h x) y)
  intro y
  apply (summable_avoid ad (lossD h y)
    (fun n => cheaper (adaptive_cost h p y n) (le_of_lt (next _)))).mono
  exact fun _ ⟨k,u⟩ => ⟨k,fun i v => not_not.mp (u i v)⟩

theorem disjoint (f : Fn M) (x : Real M) (u : covered f x) (v : rejects f x) : False := by
  obtain ⟨i,a⟩ := u
  obtain ⟨j,b⟩ := v
  exact b _ (llt (leQ i j) (next _)) (a _ (llt (leP i j) (next _)))

def wins (D₀ : FullClass M) (s : Fn M) :=
  ∀ p q, Inside p → Inside q → PlaysII s p q → (∀ i, legal i (p i)) →
    (∀ i, offered (p i) (q i)) ∧ ¬D₀ (rejects q)

/-- A winning strategy for the responder in the dyadic lottery game,
with internal support and strict miss bounds at each round. -/
theorem lottery (ad : AD M) (a : classD D₀) (b : FilterLaw D₀)
    (r : ¬D₀ (fun _ => False)) (t : tested D₀) :
    ∃ s, Inside s ∧ wins D₀ s := by
  rcases determine ad (ruleD a) with ⟨s,h,w⟩|⟨s,h,w⟩
  · have z (X) := w _ _ (ask_in h X) (answer_in h X) (plays h X)
    obtain ⟨x,e⟩ := AE.exists_mem (sampling ad h (fun X => (z X).1) t)
    have v := (z x).2 (supports _ _)
    have d : Region M (covered (answer s x)) :=
      fun y => coveredDef (FnV.fixed (answer_in h x)) y
    have p : Region M (rejects (answer s x)) := rejectsR (answer_in h x)
    exact (r (b.upward _ _ (fun y => (d y).and (p y)) (fun _ => D.no _)
      (b.inter _ _ d p e v) (fun y l => disjoint _ y l.1 l.2))).elim
  refine ⟨s,h,fun p q u v y l => ?_⟩
  have e := w p q u v y
  exact ⟨byContradiction fun z => e ⟨l,fun k => (z k).elim⟩,fun j => e ⟨l,fun _ => j⟩⟩

end Game

end Observation

end Directed
