import Directed.Laws
import FirstJump.Internal.Estimates.Content
import MartinLR.Grid.Box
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

open FirstJump.Internal.Estimates
open Reading

/-- No proper dyadic cap covers a conull event. This calculation uses
internal clopen charges, including at nonstandard precisions. -/
theorem full_price {E : Real M → Prop} (h : AE E) (c : Ceiling E ⟨i,k⟩) : pow k ≤ i := by
  have r := cap_ae (univR M) (univL 0) c
    (fun n => (h n).sub fun _ p => p.2)
  have v : size (universeSet (M:=M)) 0 = pow 0 := by
    unfold size
    rw [show slice (universeSet (M:=M)) 0 = Level 0 from by
      funext w;exact propext ⟨fun ⟨x,t,_⟩ => ⟨x,t⟩,fun ⟨x,t⟩ => ⟨x,t,trivial⟩⟩]
    exact (level_count 0).value
  change stretch (size (universeSet (M:=M)) 0) k ≤ stretch i 0 at r
  rw [v,pow,stretch_zero,stretch_zero] at r
  exact r

/-- A concrete probability experiment. First sample uniformly from
the internal interval [0,n), next draw independent fair bits. -/
structure Mixture (M : Model.{u}) where
  width : N M
  positive : 0 < width
  out : N M → Real M → Real M
  measurable : ∀ {Γ : Type u} {A : Ctx M Γ} {p : Γ → N M} {x : Γ → Real M},
    Num A p → RV A x → RV A (fun z => out (p z) (x z))

namespace Mixture
variable (ρ : Mixture M)

/-- Every simultaneous dyadic upper estimate on the sections has
average at least 1/m. Numerators are model-internal, with a common
denominator. The quantified tests include arbitrary precision. -/
def atLeast (E : Real M → Prop) (m : N M) :=
  ∀ k (f : Fn M), Inside f →
    (∀ i, i < ρ.width → Ceiling (fun x => E (ρ.out i x)) ⟨f i,k⟩) →
    times ρ.width (pow k) ≤ times m (sigma ρ.width f)

/-- o(ρ,C) ≥ 1/m via the infimum of ρ(E) over C-conull E. -/
def overlap (C : FullClass M) (m : N M) :=
  0 < m ∧ ∀ E, Region M E → C E → ρ.atLeast E m

theorem component {F : FullClass M} (l : i < ρ.width) (t : ρ.width ≤ m)
    (a : AC (fun E => AE fun x => E (ρ.out i x)) F) : ρ.overlap F m := by
  refine ⟨tll ρ.positive t,?_⟩
  intro E p e k f u q
  have r := ll (full_price (a E p e) (q i l)) (MartinLR.Grid.sum_at u l)
  exact ll (MartinLR.Grid.mul_rle t (pow k)) (MartinLR.Grid.mul_lle m r)

theorem probability : ρ.atLeast (fun _ => True) 1 := by
  intro k f u p
  have h : times ρ.width (pow k) ≤ sigma ρ.width f :=
    sigma_mono (inside_const (pow k)) u
      fun i l => full_price (certain fun _ => trivial) (p i l)
  rw [times_comm 1,times_one]
  exact h
end Mixture

namespace Design
variable (d : Design M)

/-- The entire record experiment at each name and common root is a
component. The index list is supplied by one internal object I. -/
def prior (I : M.obj) (R : Real M) (s : 0 < n) : Mixture M where
  width := n
  positive := s
  out i := d.draw (entry M I i) R
  measurable i x := d.drawD (entryD (IU823FO.V.const I) i) (RV.const R) x

theorem prior_overlap {I : M.obj} (s : 0 < n) (l : i < n) (t : n ≤ m)
    (b : TLe C (entry M I i)) (v : TLe (entry M I i) V) (a : J (entry M I i) = J V)
    (r : Root J P (entry M I i) R) :
    (d.prior I R s).overlap (d.persistent J P C V) m :=
  Mixture.component _ l t (d.higher b v a r)

end Design
end Directed
