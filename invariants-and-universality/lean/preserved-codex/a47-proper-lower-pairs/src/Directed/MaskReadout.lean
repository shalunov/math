import Directed.MaskSuccess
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


namespace MaskRead
open RR.Internal.Consumer RR.Internal.Listing.Path
variable {D : Real M → Prop} {F : Real M → Real M}
variable {L : Engine M} {r : Op M}
set_option maxHeartbeats 1800000

open RR.Internal.Listing.Lottery.Shift.Energy
variable {R₀ : Real M → Real M → Prop} {p₀ : Op M} {D₀ : Real M → Prop}

def ReadsMask (p₀ : Op M) (R₀ : Real M → Real M → Prop) (B X : Real M) :=
  ∀ R T, R₀ X R → R₀ (Inverse.toggle X (stripe B)) T →
    Listing.run p₀ (inputPair R T) = Listing.graph B

theorem LocalTable.returns (h : LocalTable D R₀ m r) (j : Solves m r p₀)
    (B : Real M) (a : D X) (b : D (Inverse.toggle X (stripe B))) :
    ReadsMask p₀ R₀ B X := by
  intro R T c d
  apply Real.by_mem
  intro i
  have v := h.correct j B (lo i) _ _ a b _ _ c d _ _ (ray_start B X) (hi i)
  rw [apply_bit,full_pair,zp] at v
  rw [←bit_one,←bit_one,Listing.graph_spec]
  exact v

theorem readout_le (q : ReadsMask p₀ R₀ B X) (u : R₀ X R)
    (v : R₀ (Inverse.toggle X (stripe B)) T) (a : TLe R Y) (b : TLe T Y) : TLe B Y := by
  have l : TLe (inputPair R T) Y :=
    join_le (Consumer.graph_le a) (Consumer.graph_le b)
  exact scans_graph.mp ((scans_of_le l).through ⟨p₀,q _ _ u v⟩)

/-- The operator is fixed before the mask. At each mask the bound
holds for the entire set of actual record pairs simultaneously. -/
theorem LocalTable.readout (h : LocalTable D R₀ m r)
    (z : Thin (fun x => ¬D x) (S n)) :
    ∃ p₀, ∀ B, Thin (fun x => ¬ ReadsMask p₀ R₀ B x) n := by
  obtain ⟨p₀,j⟩ := decoder m r
  refine ⟨p₀,fun B => (z.either (flip_thin (stripe B) z)).sub ?_⟩
  intro x w
  exact or_iff_not_imp_left.mpr fun a b => w (h.returns j B (not_not.mp a) b)

/-- Single-step table valid outside the measured exceptional set. -/
def Transition (D : Real M → Prop) (R₀ : Real M → Real M → Prop)
    (m : N M) (r : Op M) :=
  ∀ x, D x → ∀ R, R₀ x R → ∀ s, s < eight m → D ((west M).act s x) →
    ∃ T, R₀ ((west M).act s x) T ∧ applyAt r s (Listing.graph R) = Listing.graph T

theorem prune (u : fourthPower M ≤ S n) (a : primaryWidth (S n) ≤ d)
    (v : BiRegion M R₀) (l : ∀ x, D x → ∀ R, R₀ x R → bit R 0 = bit x (cp 0 0))
    (w : Transition D R₀ (pow d) r) (h : Thin (fun x => ¬D x) (S (S n))) :
    ∃ D₀, LocalTable D₀ R₀ (pow d) r ∧ Thin (fun x => ¬D₀ x) (S n) ∧
      ∀ x, D₀ x → D x := by
  obtain ⟨E,b,t⟩ := h
  obtain ⟨c,z,y⟩ := clean_bound u a (refl _) b
  have q x e := not_not.mp fun g => z x e (t x g)
  refine ⟨_,⟨c.1,v,pow_pos _,c.2.2,fun x f => l _ (q x f),?_⟩,y,q⟩
  exact fun x p R e s j f => w x (q x p) R e s j (q _ f)

theorem table_readout (u : fourthPower M ≤ S n) (a : primaryWidth (S n) ≤ d)
    (v : BiRegion M R₀) (l : ∀ x, D x → ∀ R, R₀ x R → bit R 0 = bit x (cp 0 0))
    (w : Transition D R₀ (pow d) r) (h : Thin (fun x => ¬D x) (S (S n))) :
    ∃ p₀, ∀ B, Thin (fun x => ¬ ReadsMask p₀ R₀ B x) n := by
  obtain ⟨_,l,z,_⟩ := prune u a v l w h
  exact l.readout z

end MaskRead

end Directed
