import Directed.DiffuseRows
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

namespace Labels
open RR.Internal.Consumer MaskRead
variable {D₀ : Real M → Prop} {Φ : Real M → Real M}
set_option maxHeartbeats 1900000
set_option maxRecDepth 4500

/-- Every internal finite set of degrees is allowed, with no common
bound on its size and no uniform transformation on representatives. -/
theorem finite_output_slice (ad : AD M) (g : Family J) (B : Real M) : SliceResult J B := by
  obtain ⟨_,_,_,_,p,_,_,r,d⟩ := finite_lift ad g B
  exact from_rows p r (Binary.diffuse_dominates ad r d)

/-- On one conull set the fixed finite part consists precisely of
the degree atoms, and every remaining representative computes the
entire input. -/
theorem finite_output (ad : AD M) (g : Family J) (B : Real M) :
    ∃ K, (∃ k W, Presents K k W) ∧
      (∀ d, M.mem d K ↔ Positive (fun x => M.mem d (J (join B x)))) ∧
      AE (fun x => (∀ d, M.mem d K → M.mem d (J (join B x))) ∧
        ∀ y, M.mem (degree y) (J (join B x)) → ¬M.mem (degree y) K → TLe (join B x) y) := by
  obtain ⟨K,p,q⟩ := finite_output_slice ad g B
  refine ⟨K,p.1,fun d => ?_,p.2.1.both q⟩
  constructor
  · intro h
    apply Classical.byContradiction
    intro t
    have v : AE (fun x => ¬M.mem d (J (join B x))) := by
      intro e
      have z : Thin (fun x => M.mem d (J (join B x))) e := not_not.mp fun r => t ⟨e,r⟩
      exact z.sub fun _ b => not_not.mp b
    obtain ⟨_,a,b⟩ := (p.2.1.both v).exists_mem
    exact b (a _ h)
  rintro ⟨e,v⟩
  exact not_not.mp (fun a => v ((p.2.2 _ a e).sub fun _ h b => b h))

theorem singleton_slice (ad : AD M) (g : DegreeMap J) (B : Real M) :
    (∃ y, AE (fun x => J (join B x) = degree y)) ∨
      AE (fun x => ∃ y, J (join B x) = degree y ∧ TLe (join B x) y) :=
  singleton_result g (finite_output_slice ad (singleton_family g) B)

/-- The mask quantifier is inside the almost-everywhere quantifier,
including the matching label and the internal program computing B. -/
theorem simultaneous_masks (ad : AD M) (r : Rows B k Φ D₀) (v : Diffuse k Φ) :
    AE (fun x => D₀ x ∧ Dominates B k Φ x ∧ ∀ c, TLe c B →
      let y := Inverse.toggle x c
      D₀ y ∧ Dominates B k Φ y ∧ ∀ i, i < k →
      ∃ j, j < k ∧ degree (column (Φ x) i) = degree (column (Φ y) j) ∧
        (∀ m, m < k → degree (column (Φ x) i) = degree (column (Φ y) m) → m = j) ∧
        ∃ e, Finite.Implements (join (column (Φ x) i) (column (Φ y) j)) e (bit B)) := by
  have p : Region M (fun x => D₀ x ∧ Dominates B k Φ x) :=
    fun x => (r.region x).and (coversD r.field ((RV.const B).join x) (Num.const k) x)
  apply (concurrent ad p (r.full.both (Binary.diffuse_dominates ad r v)) B).mono
  rintro x ⟨⟨u,d⟩,w⟩
  refine ⟨u,d,fun c t => ⟨(w c t).1,(w c t).2,fun i l => ?_⟩⟩
  obtain ⟨j,h,a,b⟩ := r.matching u (w c t).1 (masked_equiv x t) l
  exact ⟨j,h,a,b,Finite.compile (((join_l _ _).trans (d i l)).trans (join_l _ _))⟩

end Labels

end Directed
