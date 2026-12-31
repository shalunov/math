import Predecessor.ModelUniform

/-! Uniform finite evidence on an internal product rectangle.
No external finite subcover of a nonstandard cylinder is used. -/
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


variable {E : N M → Real M → Real M → Prop}

def interiorAt (E : N M → Real M → Real M → Prop) (G : Real M) (n : N M) (r : Real M) :=
  ∀ X Y, Agree G X n → Agree r Y n → E n X Y

theorem interiorD (d : EventD E) (G : Real M) : ChoiceDef M (interiorAt E G) := by
  intro Γ C I R i r
  apply D.allR
  apply D.allR
  let x := (RV.view (V.last C)).up
  let y := RV.view (V.last C.up)
  exact (agreeD (RV.const G) x i.up.up).imp ((agreeD r.up.up y i.up.up).imp (d i.up.up x y))

theorem interiorL (E : N M → Real M → Real M → Prop) (G : Real M) (n : N M) :
    Local n (interiorAt E G n) :=
  fun _ _ l h X Y a b => h X Y a (fun i t => (l i t).trans (b i t))

theorem interior_nested (u : ∀ i j, i ≤ j → ∀ X Y, E i X Y → E j X Y) (G : Real M) :
    nested (interiorAt E G) :=
  fun l _ h X Y a b => u _ _ l X Y (h X Y (a.mono l) (b.mono l))

def Fraction (w n : N M) (T : Real M → Prop) :=
  times (nine M) (amt universeSet (sample w) (lo w) n) <
    times (S (nine M)) (amt T (sample w) (lo w) n)

theorem restrict_fraction (q : Fraction w n T) :
    Fraction w n (onBlock T (sample w) (lo w)) := by
  have a : onBlock (onBlock T (sample w) (lo w)) (sample w) (lo w) =
      onBlock T (sample w) (lo w) := by
    funext x
    exact propext ⟨fun h => h.2,fun h => ⟨h.1,h⟩⟩
  unfold Fraction amt
  rw [a]
  exact q

/-- The relative size is a strict comparison of model integers. The
sample family is supported in w, and its membership depends only on
the first n bits. The same depth works in the generic coordinate. -/
theorem rectangle (ad : AD M) (d : Region M P) (p : NearFull P w)
    (q : EventD E) (u : ∀ i j, i ≤ j → ∀ X Y, E i X Y → E j X Y)
    (s : ∀ r, P r → ∃ i, interiorAt E G i r) (b : N M) :
    ∃ n T, b ≤ n ∧ lo w ≤ n ∧ Region M T ∧ Local n T ∧
      (∀ r, T r → InCyl r w) ∧ Fraction w n T ∧
      ∀ X Y, InCyl X (Cyl G n) → T Y → E n X Y := by
  have f : ChoiceDef M (interiorAt E G) := interiorD q G
  have h : nested (interiorAt E G) := interior_nested u G
  obtain ⟨i,v⟩ := uniform_stage ad d p f h s
  let n := plus i (plus b (lo w))
  have l : lo w ≤ n := ll (leQ _ _) (leQ _ _)
  have t : Region M (interiorAt E G n) := fun x => f (Num.const n) x
  have z := interiorL E G n
  have y : Fraction w n (interiorAt E G n) :=
    nine_tenths v t z l fun x a => h (leP _ _) x a.2
  refine ⟨n,_,ll (leP _ _) (leQ _ _),l,blockR t _ _,blockL z _ l,
    fun _ a => (sample_mem w).transfer a.1,restrict_fraction y,?_⟩
  exact fun X _ a t => t.2 X _ (agreeCyl a) (fun _ _ => rfl)

end LeastPred.Internal
