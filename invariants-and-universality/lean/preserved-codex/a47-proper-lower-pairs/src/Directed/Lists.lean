import Directed.Copies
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

variable {I : M.obj} {F : Obs M} {μ : Real M → Real M}

def copyClass (F : Obs M) (I : M.obj) (R Z : Real M) (n k : N M) : FullClass M :=
  fun E => ∀ i, i < n → F (replica I R Z i k) E

/-- The fixed-name, fixed-root prior is chosen before the auxiliary
masks. All the countably many copies preserve the same precision and
satisfy the same numerical overlap bound with that one prior. -/
theorem copies_law (d : Design M) (ad : AD M) (g : DegreeMap J)
    (h : High J P C) (v : TLe C B) (r : MartinLof P R)
    (s : 0 < n) (t : n ≤ m)
    (q : BiRegion M (fun x y => Same (F x) (F y)))
    (seeds : ∀ i, i < n → inFiber J B (join P R) T (entry M I i))
    (st : ∀ i, i < n → StableLabel J (entry M I i) ∧ StableAt F (entry M I i))
    (coverage : CoversAt μ j (unionClass F I n)) :
    ∃ ρ : Mixture M, ρ.width = n ∧ AE (fun Z =>
      Copies J P B T R Z I n ∧
      (∀ k, CoversAt μ j (copyClass F I R Z n k)) ∧
      ∀ i, i < n → ∀ k, ρ.overlap (d.persistent J P C (replica I R Z i k)) m) := by
  have b (i) (l : i < n) : TLe C (entry M I i) ∧ Root J P (entry M I i) R :=
    ⟨v.trans (seeds i l).1,r,(seeds i l).2.1⟩
  obtain ⟨ρ,u,w⟩ := simultaneous d s t b coverage
  refine ⟨ρ,u,(stable_copies ad g q st R).mono ?_⟩
  intro Z p
  have c := distinct_copies h v seeds (Z:=Z) (fun i l k => (p i l k).1)
  have l := w (replica I R Z) (fun i a k => ⟨join_l _ _,p i a k⟩)
  refine ⟨c,fun k => ?_,l.2.2⟩
  exact coverage.mono fun E e x i a => ((p i a k).2 E e).mp (x i a)

/-- Every finite initial segment of the actual checked generic board
admits this prior with the exact reciprocal length bound. The numeric
statement extends at once to every higher vertex of the same label.
A single fixed reciprocal for a whole infinite board requires a common
base for each rectangle, which the generic board does not supply. -/
theorem inverse_board_prior (d : Design M) {L : Real M → M.obj}
    (ad : AD M) (f : MapsDegrees M H) (g : DegreeMap L)
    (v : doubleBound L) (a : translated (pull M H) P) (A₀ : Real M) :
    let J := composed M H L
    ∃ C, TLe A₀ C ∧ High J P C ∧ ∃ b₀, TLe C b₀ ∧ ∀ B, TLe b₀ B →
      ∃ k, AE (fun r => MartinLof P r ∧ ∀ T, TLe (join k (join P r)) T →
        ∃ S₀ Z G₀ D₀, board J B P r T S₀ Z G₀ ∧ crows B S₀ Z G₀ D₀ ∧
          ∀ n, 0 < n → ∃ ρ : Mixture M, ρ.width = n ∧
            ∀ i, i < n → ∀ X, TLe (entry M G₀ i) X → J X = degree (join P r) →
              ρ.overlap (d.persistent J P C X) n) := by
  obtain ⟨C,u,h⟩ := high_exists ad f v a A₀
  obtain ⟨b,w,z⟩ := inverse_generic_board ad f g v a C
  refine ⟨C,u,h,b,w,fun B t => ?_⟩
  obtain ⟨k,y⟩ := z B t
  refine ⟨k,y.mono ?_⟩
  rintro r ⟨m,l⟩
  refine ⟨m,fun T p => ?_⟩
  obtain ⟨S₀,Z,G₀,D₀,U,W⟩ := l T p
  refine ⟨S₀,Z,G₀,D₀,U,W,fun n e => ⟨d.prior G₀ r e,rfl,?_⟩⟩
  intro i j X x e'
  have b := (U.1 i).1
  exact d.prior_overlap e j (refl _) ((w.trans t).trans b.1) x (b.2.1.trans e'.symm)
    ⟨m,b.2.1⟩
end Directed
