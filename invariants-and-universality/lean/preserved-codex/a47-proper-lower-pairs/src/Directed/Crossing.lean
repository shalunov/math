import Directed.Filtering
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


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800
variable {D₀ E R₀ S₀ : Real M → Prop} {L r : N M}
variable {R : N M → N M → Real M → Prop} {P₀ : N M → Prop} {Q₀ : N M → N M → Prop}

def Often (Q₀ : N M → N M → Prop) (Y : Real M) :=
  ∀ n, ∃ j, n ≤ j ∧ Q₀ j (Cyl Y j)

theorem oftenD (g : SeqDef M Q₀) (a : RV A x) :
    IU823FO.D A (fun w => Often Q₀ (x w)) := by
  apply IU823FO.D.allN
  apply IU823FO.D.exN
  let i := (Num.norm (V.last A)).up
  let j := Num.norm (V.last A.up)
  exact (i.le j).and (g j (cylD a.up.up j))

def crossing (F : Real M → Real M) (D : Real M → Prop) (Q₀ : N M → N M → Prop)
    (P₀ : N M → Prop) (m n i : N M) (x : Real M) :=
  D x ∧ earliest Q₀ P₀ m n (plus n i) (Cyl (F x) (plus n i))

theorem crossingD (g : MapD F) (d : Region M D) (q : SeqDef M Q₀)
    (p : LocalPred M P₀) (m n : N M) : ChoiceDef M (crossing F D Q₀ P₀ m n) :=
  fun i x => (d x).and (earliestD q p m n ((Num.const n).add i)
    (cylD (g x) ((Num.const n).add i)))

theorem crossing_disjoint (F : Real M → Real M) (D : Real M → Prop)
    (Q₀ : N M → N M → Prop) (P₀ : N M → Prop) (l : m ≤ n) :
    Disjoint (crossing F D Q₀ P₀ m n) := by
  intro i j x a b
  have u := (earliest_iff _ _ _ (ll l (leP _ _)) _).mp a.2
  have v := (earliest_iff _ _ _ (ll l (leP _ _)) _).mp b.2
  exact anti (drop_add ((total _ _).resolve_right (fun t => u.2.2 _ (leP _ _) t v.2.1)))
    (drop_add ((total _ _).resolve_right (fun t => v.2.2 _ (leP _ _) t u.2.1)))

theorem crossing_close (g : SeqDef M Q₀) (l : m ≤ n) (s : ∀ x, E x → D x ∧ Often Q₀ (F x))
    (w : Thin (fun x => D x ∧ ¬ (E x ↔ P₀ (Cyl (F x) m))) b₀) :
    approx E (discarded (crossing F D Q₀ P₀ m n)) b₀ := by
  apply w.sub
  intro x u
  have t : D x := by
    apply Classical.byContradiction
    intro a
    exact u ⟨fun y => (a (s x y).1).elim,fun ⟨_,z⟩ => (a z.1).elim⟩
  refine ⟨t,fun v => u ⟨?_,?_⟩⟩
  · intro y
    let R := fun j => n ≤ j ∧ Q₀ j (Cyl (F x) j)
    have r : LocalPred M R := fun j => ((Num.const n).le j).and (g j (cylD (RV.const _) j))
    obtain ⟨⟨a,p⟩,o⟩ := min_spec r ((s x y).2 n)
    obtain ⟨i,z⟩ := apart a
    refine ⟨i,t,(earliest_iff _ _ _ (ll l (leP _ _)) _).mpr ⟨v.mp y,?_,?_⟩⟩
    · rwa [←z]
    intro j h k e
    exact o j (by rwa [z]) ⟨h,e⟩
  rintro ⟨i,_,h⟩
  exact v.mpr ((earliest_iff _ _ _ (ll l (leP _ _)) _).mp h).1

end Predictor

end Directed
