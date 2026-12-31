import Directed.Marginal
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

namespace Design
variable {d : Design M} {I : M.obj} {F : Obs M} {μ : Real M → Real M}

/-- Conditional comparison at one finite family. There is just one
chart tape for every construction. The prior is already fixed on
the whole record experiment before that tape is drawn. -/
theorem conditional_bounds (d : Design M) (ad : AD M) (g : DegreeMap J)
    (q : BiRegion M (fun x y => Same (F x) (F y)))
    (f : ∀ x y, degree x = degree y → Same (F x) (F y))
    (h : High J P C) (p : TLe C B) (r : MartinLof P R) (s : 0 < n) (t : n ≤ m)
    (base : ∀ i, i < n → inFiber J B (join P R) T (entry M I i))
    (coverage : CoversAt μ j (unionClass F I n))
    (st : ∀ i, i < n → StableLabel J (entry M I i) ∧ StableAt F (entry M I i))
    (a : ∀ i, i < n → d.Alphabet (entry M I i) R)
    (v : ∀ i, i < n → d.Marginals (entry M I i) R) :
    ∃ ρ : Mixture M, ρ.width = n ∧ AE (fun Z => d.Result J F μ P C B T R Z I n m j ρ) := by
  obtain ⟨ρ,e,w⟩ := d.rectangle_law ad h p r s t base coverage
  exact ⟨ρ,e,(common_draw ad g q f st a v).mono w⟩

/-- Common cutoff obtained through the retained monograph and inverse
providers. The kernel sampler and width schedule are fixed before the
lower cutoff. Input coverage is tested at one specific list only. -/
theorem printed_comparison (d : Design M) {L : Real M → M.obj} (ad : AD M)
    (field : MapsDegrees M H) (l : DegreeMap L) (v : doubleBound L)
    (law : translated (pull M H) P)
    (q : BiRegion M (fun x y => Same (F x) (F y)))
    (f : ∀ x y, degree x = degree y → Same (F x) (F y))
    (kernel : Real M → Real M → Real M) (width : Fn M) (A₀ : Real M) :
    let J := composed M H L
    ∃ C, TLe A₀ C ∧ High J P C ∧ ∀ B, TLe C B →
      ∀ R, MartinLof P R → ∀ T j n, 0 < j → 0 < n → n ≤ width j →
      ∀ I, (∀ i, i < n → inFiber J B (join P R) T (entry M I i)) →
      CoversAt (kernel R) j (unionClass F I n) →
      (∀ i, i < n → StableLabel J (entry M I i) ∧ StableAt F (entry M I i)) →
      (∀ i, i < n → d.Alphabet (entry M I i) R) →
      (∀ i, i < n → d.Marginals (entry M I i) R) →
      ∃ ρ : Mixture M, ρ.width = n ∧
        AE (fun Z => d.Result J F (kernel R) P C B T R Z I n (width j) j ρ) := by
  obtain ⟨C,e,h⟩ := high_exists ad field v law A₀
  exact ⟨C,e,h,fun _ p _ r _ _ _ _ s t _ b c z a m =>
    d.conditional_bounds ad (composed_degree field l) q f h p r s t b c z a m⟩
end Design
end Directed
