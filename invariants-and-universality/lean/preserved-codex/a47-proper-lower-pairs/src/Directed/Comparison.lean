import Directed.Recover
import InverseOrdinary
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

def Comparison (d : Design M) (J : Real M → M.obj) (F : Obs M)
    (μ : Real M → Real M) (P C B T R Q : Real M) (I : M.obj) (n m j : N M) :=
  ∃ D₀, Plans J Q I D₀ n ∧ ∃ ρ : Mixture M, ρ.width = n ∧
    AE (fun Z => d.Result J F μ P C B T R Z I n m j ρ ∧
      d.Listed J P C Q (join T (Program.readout Z d.bits)) R Z I D₀ n)

/-- Prior and lower masks are fixed before the common chart draw. -/
theorem with_rows (d : Design M) (ad : AD M) (g : DegreeMap J)
    (q : BiRegion M (fun x y => Same (F x) (F y)))
    (f : ∀ x y, degree x = degree y → Same (F x) (F y))
    (h : High J P C) (p : TLe C B) (r : MartinLof P R) (s : 0 < n) (t : n ≤ m)
    (low : ∀ A₀, TLe B A₀ → ∃ U V, lowerPlan J Q A₀ U V)
    (base : ∀ i, i < n → inFiber J B (join P R) T (entry M I i))
    (coverage : CoversAt μ j (unionClass F I n))
    (st : ∀ i, i < n → StableLabel J (entry M I i) ∧ StableAt F (entry M I i))
    (a : ∀ i, i < n → d.Alphabet (entry M I i) R)
    (v : ∀ i, i < n → d.Marginals (entry M I i) R) :
    d.Comparison J F μ P C B T R Q I n m j := by
  obtain ⟨D₀,w⟩ := plans (I:=I) (n:=n) ad (fun i e => low _ (base i e).1)
  obtain ⟨ρ,u,z⟩ := d.rectangle_law ad h p r s t base coverage
  refine ⟨D₀,w,ρ,u,((common_draw ad g q f st a v).both (prepared ad w v)).mono ?_⟩
  rintro Z ⟨c,b⟩
  have e := z Z c
  refine ⟨e,listed ad g h p base w c b ?_⟩
  exact fun x i l k j => ((e.2.2.2.2.2.resolve_left x) i l k j).1

def Cutoff (d : Design M) (J : Real M → M.obj) (F : Obs M) (P Q A₀ : Real M)
    (kernel : Real M → Real M → Real M) (width : Fn M) :=
  ∃ C, TLe A₀ C ∧ High J P C ∧ ∀ B, TLe C B →
    ∀ R, MartinLof P R → ∀ T j n, 0 < j → 0 < n → n ≤ width j →
    ∀ I, (∀ i, i < n → inFiber J B (join P R) T (entry M I i)) →
    CoversAt (kernel R) j (unionClass F I n) →
    (∀ i, i < n → StableLabel J (entry M I i) ∧ StableAt F (entry M I i)) →
    (∀ i, i < n → d.Alphabet (entry M I i) R) →
    (∀ i, i < n → d.Marginals (entry M I i) R) →
    d.Comparison J F (kernel R) P C B T R Q I n (width j) j

/-- The inputs are ordinary degree maps. The conclusion includes the
unconditional undirected lower-row theorem. The directed comparison is
at a given finite set of names with the stated observation coverage. -/
theorem ordinary_comparison (d : Design M) {K L : Real M → M.obj} (ad : AD M)
    (field : DegreeMap K) (l : DegreeMap L) (v : doubleBound L) (law : imageLaw K P)
    (q : BiRegion M (fun x y => Same (F x) (F y)))
    (f : ∀ x y, degree x = degree y → Same (F x) (F y)) :
    ∃ J : Real M → M.obj, DegreeMap J ∧ (∀ x y, L x = degree y → J x = K y) ∧
      imageLaw J P ∧ OnCone (readsUpper J) ∧ ∀ Q, rectangles J P Q ∧
        ∀ A₀ kernel width, d.Cutoff J F P Q A₀ kernel width := by
  obtain ⟨H,b,rfl⟩ := (degree_graph_iff K).mp field
  have t := law.translated field
  have g := composed_degree b l
  refine ⟨composed M H L,g,?_,(imageLaw_iff ad g).mpr (translated_comp ad l v t),
    actual_minimum ad b v t,fun Q => ⟨inverse_rectangles ad b l v t Q,?_⟩⟩
  · intro x y e
    exact congrArg (IU823FO.read M H) e
  intro A₀ kernel width
  obtain ⟨k,w⟩ := lower_plan ad b v t Q
  obtain ⟨C,u,h⟩ := high_exists ad b v t (join A₀ k)
  refine ⟨C,(join_l _ _).trans u,h,?_⟩
  intro B p R r T j n _ s m I x y z a e
  exact d.with_rows ad g q f h p r s m
    (fun _ l => w _ (((join_r _ _).trans u).trans (p.trans l))) x y z a e
end Design

end Directed
