import Directed.FiberCarrier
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

namespace Game
variable {a₀ b₀ : Γ → Fn M} {r : Γ → N M}
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid RR.Internal.Cubical
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ b₁ c₁ d₁ u v w₁ : N M} {f₁ g₁ : Fn M} {U₀ : N M → Prop}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4900

theorem exact_borel (ad : AD M) (s : Sampler μ) (a : Same D₀ (law (experiment μ))) :
    ∃ ν, BorelSampler ν ∧ Same D₀ (law (experiment ν)) := by
  obtain ⟨ν,b,w⟩ := version_sampler ad s
  refine ⟨ν,b,fun E e => ?_⟩
  rw [a E e,experiment_iff ad s e,experiment_iff ad b.1 e]
  constructor
  · intro h
    apply (w.both h).mono
    intro R v
    apply (v.1.both v.2).mono
    rintro x ⟨u,y⟩
    rwa [← u]
  intro h
  apply (w.both h).mono
  intro R v
  apply (v.1.both v.2).mono
  rintro x ⟨u,y⟩
  rwa [u]

theorem disintegrate (ad : AD M) (dc : DC M) (r : classD D₀) (d : FilterLaw D₀)
    (p : probability D₀)
    (m : ∀ L, Region M L → (D₀ (fun z => L (fstTape z)) ↔ AE L)) :
    ∃ ν, BorelSampler ν ∧ Same D₀ (law (experiment ν)) := by
  obtain ⟨σ,s,b⟩ := p
  have z (L) (l : Region M L) (t : AE L) : law (rootMap σ) L :=
    (b (fun z => L (fstTape z)) (fun x => l (fstD x))).mp ((m _ l).mpr t)
  obtain ⟨μ,u,q⟩ := pooled_dominates ad s z
  have a : AC D₀ (law (experiment μ)) := fun E e l => (b _ e).mpr (q E e l)
  obtain ⟨ν,v,h⟩ := exact_by_clip ad dc r d u a (fun _ l => (m _ l).mp)
  exact exact_borel ad v h

theorem joint_kernel (ad : AD M) (dc : DC M) (g : DegreeMap J) (h : imageLaw J P)
    (t : High J P C) (r : regular F) :
    ∃ μ, BorelSampler μ ∧ Same (idealFull (joint J F P)) (law (experiment μ)) := by
  have u := joint_regular ad g h t r
  exact disintegrate ad dc (ideal_coded u.1) (ideal_filter ad u) (represents_field ad dc u)
    (fun _ l => marginal_fair ad t ((imageLaw_iff ad g).mp h) r l)

def prepared (J : Real M → M.obj) (F : Obs M) (P : Real M) (μ : Real M → Real M → Real M) :=
  BorelSampler μ ∧ Same (idealFull (joint J F P)) (law (experiment μ)) ∧
    represented J F μ P ∧ OnCone (fun X => ∀ R, Root J P X R →
      Edge.Weak X R ∧ AC (F X) (outputLaw (join X (join P R))) ∧
        F X (fun v => protectedAt X (experiment μ) (join R v)))

theorem prepare (ad : AD M) (dc : DC M) (g : DegreeMap J) (h : imageLaw J P)
    (t : High J P C) (r : regular F) (v : OnCone (visible J F)) :
    ∃ μ, prepared J F P μ := by
  obtain ⟨μ,b,a⟩ := joint_kernel ad dc g h t r
  exact ⟨μ,b,a,conditional_parts ad g h t r v b.1 a⟩

theorem ordinary_conditional {K L : Real M → M.obj} (ad : AD M) (dc : DC M)
    (field : DegreeMap K) (l : DegreeMap L) (v : doubleBound L) (a : imageLaw K P) :
    ∃ J : Real M → M.obj, DegreeMap J ∧ (∀ x y, L x = degree y → J x = K y) ∧
      imageLaw J P ∧ OnCone (readsUpper J) ∧ (∃ C, High J P C) ∧
      ∀ F, regular F → OnCone (visible J F) →
        ∃ μ, prepared J F P μ ∧
          (observationCase J F P ∨ ∀ B, Positive (badRoot J F P B μ)) := by
  obtain ⟨J,g,e,h,t,⟨C,u⟩,w⟩ := ordinary_criterion ad dc field l v a
  refine ⟨J,g,e,h,t,⟨C,u⟩,fun F r z => ?_⟩
  obtain ⟨μ,b⟩ := prepare ad dc g h u r z
  refine ⟨μ,b,or_iff_not_imp_left.mpr fun y => ?_⟩
  exact obstruction_mass ad g h u r z b.1.1 (fun _ d => (b.2.1 _ d).mpr)
    (fun p => y ((w F r).mp p))

end Game

end Observation

end Directed
