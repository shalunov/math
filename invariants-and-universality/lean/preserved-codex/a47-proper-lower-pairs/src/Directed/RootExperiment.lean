import Directed.ObservationLaw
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

/-- The joint class at a vertex includes every actual root. -/
def joint (J : Real M → M.obj) (F : Obs M) (P : Real M) : Obs M :=
  fun X E => ∀ R, Root J P X R → F X (fun y => E (join R y))

theorem rootD (g : DegreeMap J) (P : Real M) : BiRegion M (Root J P) :=
  fun x r => (mlD (RV.const P) r).and
    ((g.1.graph x).eq (V.degree ((RV.const P).join r)))

theorem roots_enum (g : DegreeMap J) (ad : AD M) (h : High J P C) (t : TLe C X) :
    ∃ I, (∀ i, Root J P X (entry M I i)) ∧ ∀ R, Root J P X R → ∃ i, entry M I i = R := by
  obtain ⟨Y,y⟩ := g.2.1 X
  let L₀ := fun i R => Root J P X R ∧
    ∀ Z, Root J P X Z → Finite.Implements Y i (bit Z) → R = Z
  have r : Region M (Root J P X) := fun z => rootD g P (RV.const X) z
  have d : ChoiceDef M L₀ := by
    intro Γ A _ _ i x
    apply (r x).and
    apply allR
    let z := RV.view (V.last A)
    exact (r z).imp ((Program.implementsD (RV.const Y) i.up z).imp (Path.eqD x.up z))
  have b (i) : ∃ R, L₀ i R := by
    by_cases v : ∃ R, Root J P X R ∧ Finite.Implements Y i (bit R)
    · obtain ⟨R,a,q⟩ := v
      exact ⟨R,a,fun Z _ l => Real.by_bit (fun n => (q _ _).mp (l.gives n))⟩
    obtain ⟨R,p⟩ := h.root t
    exact ⟨R,p,fun Z a l => (v ⟨Z,a,l⟩).elim⟩
  obtain ⟨I,l⟩ := real_choice ad d b
  refine ⟨I,fun i => (l i).1,fun R p => ?_⟩
  have v := (join_r _ _).trans ((degree_eq _ _).mp (p.2.symm.trans y)).1
  obtain ⟨i,e⟩ := Finite.compile v
  exact ⟨i,(l i).2 R p e⟩

def atomicMix (M : Model) (I : M.obj) (σ : Real M → Real M) (a : Real M) :=
  join (entry M I (index (fstTape a))) (σ (sndTape a))

theorem joint_probability (ad : AD M) (g : DegreeMap J) (h : High J P C) (t : TLe C X)
    (p : probability (F X)) : probability (joint J F P X) := by
  obtain ⟨I,a,u⟩ := roots_enum g ad h t
  obtain ⟨σ,m,e⟩ := p
  have r : MapD (atomicMix M I σ) :=
    fun x => (entryD (V.const I) (indexD (fstD x))).join (m (sndD x))
  refine ⟨_,r,fun E d => ?_⟩
  have v : Region M (fun x => E (atomicMix M I σ x)) := fun x => d (r x)
  unfold law
  rw [fubini false ad v]
  have y (R) : Region M (fun x => E (join R x)) := fun x => d ((RV.const R).join x)
  constructor
  · intro b
    apply certain
    intro z
    apply (AE.mono ((e _ (y _)).mp (b _ (a (index z)))))
    intro s c
    change E (atomicMix M I σ (join z s))
    simpa only [atomicMix,fst_join,snd_join] using c
  intro b R l
  obtain ⟨i,rfl⟩ := u R l
  obtain ⟨w,q,z⟩ := index_hit b i
  apply (e _ (y _)).mpr
  apply z.mono
  intro s c
  change E (atomicMix M I σ (join w s)) at c
  simpa only [atomicMix,fst_join,snd_join,q] using c

end Observation

end Directed
