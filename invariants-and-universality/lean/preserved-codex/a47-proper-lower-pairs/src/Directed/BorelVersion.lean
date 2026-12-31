import Directed.ListExhaustion
import FirstJump.Internal.Estimates.Lower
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

theorem version (ad : AD M) (d : MapD σ) : ∃ C τ, MapD τ ∧
    (∀ t, Reads C t (τ t)) ∧ AE (fun t => σ t = τ t) := by
  let X := M.power M.omega
  let P := fun z => ∃ t : Real M, z = M.ordered t.v (σ t).v
  have p : D (base M) P := by
    apply D.exR
    let x := RV.view (V.last (base M))
    exact (V.root M).up.eq (x.v.ord (d x).v)
  obtain ⟨R,e⟩ := sep (M.power (M.power X)) p
  have b : Typed M R := by
    intro z l
    obtain ⟨t,rfl⟩ := ((e z).mp l).2
    exact ⟨_,_,rfl⟩
  have q : Total M R := fun t => ⟨σ t,(e _).mpr
    ⟨pair_bound ((M.power_spec _ _).mpr t.sub) ((M.power_spec _ _).mpr (σ t).sub),t,rfl⟩⟩
  obtain ⟨G,C,E,w,s,v⟩ := printed_local_selection_measure_821 M ad R b q
  let τ := fun t => (w.2.1 t).choose
  have u (t) : Rel G t (τ t) := (w.2.1 t).choose_spec
  have a (t) : Reads C t (τ t) := (read_rel w.1).mp (u t)
  have g : Field (fun t => (τ t).v) := by
    refine ⟨G,fun z => ?_⟩
    rw [w.1]
    constructor
    · rintro ⟨t,y,rfl,y₀⟩
      exact ⟨t,by rw [reads_unique y₀ (a t)]⟩
    rintro ⟨t,rfl⟩
    exact ⟨t,_,rfl,a t⟩
  refine ⟨C,τ,fun x => g.graph x,a,fun k => (RR.Internal.thin_level s k).sub ?_⟩
  intro t y
  apply byContradiction
  intro l
  obtain ⟨t',r⟩ := ((e _).mp (v t _ l (u t))).2
  obtain ⟨i,j⟩ := op_inj (M:=M) r
  exact y ((congrArg σ (Real.ext i)).trans (Real.ext j).symm)

def BorelSampler (μ : Real M → Real M → Real M) :=
  Sampler μ ∧ ∃ C, ∀ R x, Reads C (join R x) (μ R x)

theorem version_sampler (ad : AD M) (s : Sampler μ) : ∃ ν, BorelSampler ν ∧
    AE (fun R => AE (fun x => μ R x = ν R x)) := by
  let σ := fun t => μ (fstTape t) (sndTape t)
  have d : MapD σ := fun t => s (fstD t) (sndD t)
  obtain ⟨C,τ,w,a,v⟩ := version ad d
  refine ⟨fun R x => τ (join R x),⟨fun r x => w (r.join x),C,fun _ _ => a _⟩,?_⟩
  have t := fubini_out false ad (P:=fun t => σ t = τ t) (fun x => Path.eqD (d x) (w x)) v
  change AE (fun x => AE (fun y => σ (join x y) = τ (join x y))) at t
  simpa only [σ,fst_join,snd_join] using t

theorem version_coverage {τ : Real M → Real M} (e : AE (fun x => σ x = τ x))
    (v : CoversAt σ j D₀) : CoversAt τ j D₀ := by
  obtain ⟨k,q,p,t⟩ := v
  refine ⟨k,q,p,fun E r h => (t E r h).ae ?_⟩
  intro n
  apply (e n).sub
  rintro x ⟨a,b⟩ l
  exact b (by rwa [l])

theorem version_available {ν : Real M → Real M → Real M}
    (e : AE (fun R => AE (fun x => μ R x = ν R x)))
    (v : Available J F μ w₀ P B) : Available J F ν w₀ P B := by
  intro j l
  apply ((v j l).both e).mono
  rintro R ⟨y,w⟩ b
  obtain ⟨T,z,n,I,p,c,f,u⟩ := y b
  exact ⟨T,z,n,I,p,c,f,version_coverage w u⟩

end Observation

end Directed
