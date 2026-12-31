import MartinLR.Transfer.MeshCompact

/-! A finite observation true on every exact pair of graphs is already
true on all sufficiently fine pairs of integral grids. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid RR.Internal.Cubical BitOrder
namespace CDF
variable {c x z u v n m j : N M} {f : Fn M} {a b y t r : Real M}

namespace Kernel
variable {k l T r s i h : N M} {H : N M → Fn M} {g : Fn M}
  {I J K L : Γ → N M}

namespace Mesh
variable {b m w a : N M} {F : Γ → Fn M} {W X : Γ → N M}

abbrev Pred3 (M : Model.{u}) := N M → N M → N M → Prop

def Pred3D (P : Pred3 M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {I J K : Γ → N M}, Num A I → Num A J → Num A K →
    D A (fun w => P (I w) (J w) (K w))

variable {P : Pred3 M}

theorem stabilize (r : Regular h n f) (s : Regular h n g) (p : Pred3D P)
    (z : ∀ R B C, Exact h n f R B → Exact h n g R C →
      P (pack (n+l) R h) (pack (n+l) B h) (pack (n+l) C h)) :
    ∃ k, ∀ R B C, AtMesh h n f R B (l+k) → AtMesh h n g R C (l+k) →
      P (pack (n+l) R h) (pack (n+l) B h) (pack (n+l) C h) := by
  apply Classical.byContradiction
  intro e
  let Q := fun k R B C => AtMesh h n f R B (l+k) ∧ AtMesh h n g R C (l+k) ∧
    ¬P (pack (n+l) R h) (pack (n+l) B h) (pack (n+l) C h)
  have a : ThreeD Q := fun i x y u =>
    (meshD h n r.defined x y ((Num.const _).add i)).and
      ((meshD h n s.defined x u ((Num.const _).add i)).and
        (p (packD (Num.const _) x (Num.const _)) (packD (Num.const _) y (Num.const _))
          (packD (Num.const _) u (Num.const _))).neg)
  have b (k) : Local3 Q k (cp h (n+l+k)) := by
    intro R B C R' B' C' x y u q
    have l' := radius h (n+l) k
    have u' := q.2.2
    rw [local_pack (x.mono l'),local_pack (y.mono l'),local_pack (u.mono l')] at u'
    rw [show n+l+k=n+(l+k) by grind] at x y u
    exact ⟨keep x y q.1,keep x u q.2.1,u'⟩
  have t (i j) (v : i≤j) (R B C) (a : Q j R B C) : Q i R B C :=
    ⟨restrict r (monoR _ v) a.1,restrict s (monoR _ v) a.2.1,a.2.2⟩
  have w (k) : ∃ R B C, Q k R B C := by
    apply Classical.byContradiction
    intro u
    exact e ⟨k,fun R B C x y => not_not.mp (fun t => u ⟨R,B,C,x,y,t⟩)⟩
  obtain ⟨R,B,C,j⟩ := compact3 a b t w
  exact (j 0).2.2 (z R B C (fun k => restrict r (leQ l k) (j k).1)
    (fun k => restrict s (leQ l k) (j k).2.1))

def scaled (h n k : N M) (f : Fn M) :=
  multiply (volume (pow k) h) (spread (pow n) (pow k) h f)

theorem force_cells (r : Regular h n f) (s : Regular h n g) (p : Pred3D P)
    (z : ∀ R B C, Exact h n f R B → Exact h n g R C →
      P (pack (n+l) R h) (pack (n+l) B h) (pack (n+l) C h)) :
    ∃ k, ∀ i j t, i<volume (pow (n+l)*pow k) h →
      j<volume (pow (n+l)*pow k) h → t<volume (pow (n+l)*pow k) h →
      Fits h (pow (n+l)*pow k) (scaled h n (l+k) f) i j →
      Fits h (pow (n+l)*pow k) (scaled h n (l+k) g) i t →
      P (shrink (pow (n+l)) (pow k) h i) (shrink (pow (n+l)) (pow k) h j)
        (shrink (pow (n+l)) (pow k) h t) := by
  obtain ⟨k,a⟩ := stabilize r s p z
  refine ⟨k,fun i j t x y u e v => ?_⟩
  rw [←powPlus] at x y u e v
  obtain ⟨R,rfl⟩ := represented x
  obtain ⟨B,rfl⟩ := represented y
  obtain ⟨C,rfl⟩ := represented u
  rw [project,project,project]
  rw [show n+l+k=n+(l+k) by grind] at e v
  rw [powPlus n (l+k)] at e v
  exact a R B C (lift_scaled r.defined rfl rfl e) (lift_scaled s.defined rfl rfl v)

end Mesh
end Kernel
end CDF
end MartinLR.Transfer
