import Directed.FixedCarrier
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

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

open Reading Predictor
variable {σ : Real M → Real M} {D₀ : FullClass M}
variable {K G₀ I I₀ : M.obj} {v v₀ : Γ → M.obj}

/-- The reverse null implication for the joint root class.
Events outside the good tape set will be filled in by the entire space. -/
def represented (J : Real M → M.obj) (F : Obs M) (μ : Real M → Real M → Real M) (P : Real M) :=
  ∀ L : Real M → Real M → Prop, BiRegion M L →
    OnCone (fun X => ∀ R, Root J P X R → F X (L R)) →
    AE (fun R => law (μ R) (L R))

/-- Individual absolute continuity at every actual root above the cutoff. -/
def dominated (J : Real M → M.obj) (F : Obs M) (μ : Real M → Real M → Real M) (P B : Real M) :=
  ∀ X, TLe B X → ∀ R, Root J P X R → AC (F X) (law (μ R))

theorem family_below (d : dominated J F μ P B) (r : MartinLof P R) :
    AC (family J F P B R T) (law (μ R)) :=
  fun _ q v X b => d X b.1 R ⟨r,b.2.1⟩ _ q v

def uniformAt (J : Real M → M.obj) (F : Obs M) (μ : Real M → Real M → Real M)
    (P B Q R : Real M) :=
  ∀ T, TLe (join Q R) T → agrees J F μ P B R (join Q R) T

theorem uniformAtD (g : DegreeMap J) (h : Coded F) (s : Sampler μ) (P B Q : Real M) :
    Region M (uniformAt J F μ P B Q) := by
  intro Γ A _ r
  apply allR
  let x := RV.view (V.last A)
  let w := (RV.const Q).join r.up
  exact (D.TLe w x).imp (agreesD g h s P B r.up w x)

theorem principal (ad : AD M) (dc : DC M) (g : DegreeMap J) (h : Coded F)
    (s : Sampler μ) (p : ∀ X, TLe B X → probability (F X))
    (d : dominated J F μ P B) (r : MartinLof P R)
    (u : uniformAt J F μ P B Q R) (w : TLe (join Q R) T) :
    carrier (μ R) (family J F P B R T) (limitSet (basis J F μ P B Q R)) := by
  have b (T) : classD (family J F P B R T) :=
    fun v => familyD g h P B (RV.const R) (RV.const T) v
  have a : MapD (μ R) := fun x => s (RV.const R) x
  have e : Inside (basis J F μ P B Q R) :=
    graph_exists (basisD g h s P B Q (RV.const R) (Num.norm (V.root M)))
  apply carrier_limit ad dc a (b _) (family_filter ad p) (family_below d r) e
  intro i
  apply (u T w _ _).mp
  have t : LocalPred M (fit (μ R) (family J F P B R (join Q R)) (ev i)) :=
    fun n => fitD g h s P B (RV.const R) (RV.const _) (Num.const _) n
  exact (min_spec t (fit_exists ad dc a (b _) (family_filter ad p) _)).1

theorem maximal (ad : AD M) (dc : DC M) (g : DegreeMap J) (h : Coded F)
    (s : Sampler μ) (p : ∀ X, TLe B X → probability (F X))
    (d : dominated J F μ P B) (m : represented J F μ P) (Q : Real M) :
    AE (fun R => uniformAt J F μ P B Q R → law (μ R) (limitSet (basis J F μ P B Q R))) := by
  let L₀ := fun R z => uniformAt J F μ P B Q R → limitSet (basis J F μ P B Q R) z
  have v : BiRegion M L₀ := fun r z => (uniformAtD g h s P B Q r).imp (limitD g h s P B Q r z)
  have a : OnCone (fun X => ∀ R, Root J P X R → F X (L₀ R)) := by
    refine ⟨join B Q,fun X w R r => ?_⟩
    have y := (join_l _ _).trans w
    by_cases u : uniformAt J F μ P B Q R
    · let T := join X (join P R)
      have t : TLe (join Q R) T :=
        join_le (((join_r _ _).trans w).trans (join_l _ _)) ((join_r _ _).trans (join_r _ _))
      have z := (principal ad dc g h s p d r.1 u t).1 X ⟨y,r.2,rfl⟩
      exact ((p X y).filter ad).upward _ _ (fun x => limitD g h s P B Q (RV.const R) x)
        (fun x => v (RV.const R) x) z (fun _ z _ => z)
    exact ((p X y).filter ad).upward _ _ (univR M) (fun x => v (RV.const R) x)
      ((p X y).filter ad).full (fun _ _ z => (u z).elim)
  exact (m _ v a).mono fun _ z u => AE.mono z fun _ l => l u

/-- One cutoff works simultaneously at every larger upper degree.
This needs only the reverse joint null implication. -/
theorem full_family (ad : AD M) (dc : DC M) (g : DegreeMap J) (h : Coded F)
    (s : Sampler μ) (p : ∀ X, TLe B X → probability (F X))
    (d : dominated J F μ P B) (m : represented J F μ P) :
    ∃ Q, AE (fun R => ∀ T, TLe (join Q (join P R)) T →
      Same (family J F P B R T) (law (μ R))) := by
  obtain ⟨Q,l⟩ := fixed_carrier ad g h s P B
  refine ⟨Q,((l.both (random_ae P)).both (maximal ad dc g h s p d m Q)).mono ?_⟩
  rintro R ⟨⟨u,r⟩,a⟩ T w E e
  have b := principal ad dc g h s p d r u
    ((join_le (join_l _ _) ((join_r _ _).trans (join_r _ _))).trans w)
  exact ⟨fun t => AE.mono (AE.both (a u) (b.2 E e t)) fun _ z => z.2 z.1,
    family_below d r E e⟩

end Observation

end Directed
