import MartinLR.Passage.Cylinders
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}
open Shift
open RR.Internal.Listing.Lottery.Shift.Energy (cond)
variable {C e l : N M} {L : Real M → Table M}

variable {F : Real M → M.obj} {W : Process M} {J : Catalog X} {Z f : Real M} {c₀ : Coins m}

/-- Pointwise data on the closed piece, at the actual mark. The upper
codes are locally fixed there. The summability hypothesis is the
pointwise ordering bound at input X joined with the variable tape. -/
structure Piece (B X f : Real M) (J : Catalog X) (e C : N M) (W : Process M) : Prop where
  code : Scalar W
  fixed : locallyRead B W
  point : ∀ r, ¬OpenAt B 0 r → ∃ Y,
    IU8114.Finite.Implements (join f r) e (Cyl Y) ∧ MartinLof (jump (join X r)) Y ∧
    Summable (universal (join X r)) Y (atTape W r) C ∧
    ∀ i, W i r < J.count i ∧ Ordering i (W i r)

def leafOrder (W : Process M) (d : N M) : Process M :=
  fun i y => W i (sample (Cyl y d))

theorem Piece.lower (p : Piece B X f J e C W) : lowerPiece B X f e := by
  intro r h
  obtain ⟨Y,u,b,_⟩ := p.point r h
  exact ⟨Y,u,b⟩

theorem Piece.leaves (p : Piece B X f J e C W) (t : N M) :
    ∃ d, ∀ m, ∀ c : Coins m, d ≤ c.width →
      Sampled B X (reader f e) (leafOrder W c.width) c C t ∧
      ∀ i, i < t → ∀ y, Reading.leftIn B c.width y →
        leafOrder W c.width i y < J.count i ∧ Ordering i (leafOrder W c.width i y) := by
  obtain ⟨a,h,g⟩ := common_depth p.code p.fixed t
  obtain ⟨j,u⟩ := represented B a
  refine ⟨plus a j,?_⟩
  intro m c l
  have b := ll (leP _ _) l
  have q (y x : Real M) (z : Agree y x a) (w : ¬OpenAt B 0 x) (i : N M) (k : i < t) :
      leafOrder W c.width i y = W i x := by
    have v := (g i k x).resolve_left (fun o => w ((covered _ _ _).mpr ⟨_,o⟩))
    exact (v _ (fun s r => (z s r).symm.trans (agreeCyl (sample_mem (Cyl y c.width)) s
      (tll r b)))).symm
  have m₀ := u _ (ll (leQ _ _) l)
  constructor
  · refine ⟨ll h b,fun i x => p.code i (sampleD (cylD x (Num.const _))),?_,?_⟩
    · intro i _ y y' z
      unfold leafOrder
      rw [cyl_eq z]
    intro y h'
    obtain ⟨x,z,w⟩ := m₀ y h'
    obtain ⟨Y,v,_,s,_⟩ := p.point x w
    exact ⟨x,Y,atTape W x,z.mono h,tapeIn p.code x,s,fun i k =>
      ⟨q y x z w i k,fun _ => firstWord_eq v i⟩⟩
  intro i k y h'
  obtain ⟨x,z,w⟩ := m₀ y h'
  obtain ⟨_,_,_,_,v⟩ := p.point x w
  rw [q y x z w i k]
  exact v i

/-- Finite numerical conditions on the clopen approximants, the upper
order process and the closed approximating cylinders. -/
def Approximated (B : Real M) (J : Catalog X) (Z : Real M) (W : Process M) :=
  ∀ t b, ∃ m, ∃ c : Coins m, b ≤ c.width ∧ ∀ n, n < t → ∃ F d,
    Terminal c F n (J.count n) d ∧ ∀ l r, n ≤ l → l ≤ c.width → ∃ E,
      Approx B J Z (leafOrder W c.width) F c t n d l r E

theorem Piece.presentation (p : Piece B X f J e C W) (a : Approximated B J Z W) :
    Presentation B X (reader f e) (clopen J Z) C := by
  intro t
  obtain ⟨b,h⟩ := p.leaves t
  obtain ⟨m,c,v,q⟩ := a t b
  obtain ⟨d,k⟩ := h m c v
  exact ⟨m,c,_,d,fun n l => ApproxOrders.empirical ⟨k n l,q n l⟩ d l⟩

theorem input_tape (ad : AD M) (dc : DC M) (d : DegreeMap F) (u : OnCone (Raises F)) :
    ∃ b, ∀ X, TLe b X → ∀ (B f Z : Real M) (J : Catalog X) (e C l : N M) (W : Process M),
      F X = degree f → MartinLof X Z → Piece B X f J e C W → Approximated B J Z W →
      ¬Thin (fun r => ¬OpenAt B 0 r) l →
      ∃ r Y, InputWitness F B X f Z J e r Y := by
  obtain ⟨b,h⟩ := clopen_tape ad dc d u
  exact ⟨b,fun X z B f Z J e C l _ g m p a =>
    h X z B f Z J e C l g m p.lower (p.presentation a)⟩

end MartinLR.Weighted
