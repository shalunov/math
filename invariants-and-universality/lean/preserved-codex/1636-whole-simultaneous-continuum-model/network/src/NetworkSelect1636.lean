import NetworkPlan1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Network
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Fold Exponents
variable {G H D' : GroupCode V}
variable {P' : Presentation V X} {Q' : Presentation V Y} {R' : Presentation V U}
open Cyclic (Arrow part partD)
open Adic (atN chart SequenceD assemble assembleD at_assemble entry samples)
open Normalized (Internal Regular)
open Summands (compose)
variable {C : Cube G V.omega} {i' j' n m : V.N} {u w v l s : V.obj}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
variable {x' y' z' : Point G} {p' : Point C.H} {T : Closure.Self V}
variable {𝒟 : Type} {𝒲 : V.Ctx 𝒟}
open FiniteForm (Axis Form Word Aligned Pool Input pooled feed)
open Discrete (Words Action)
variable {h g c b B₀ R₀ F₀ S₀ : V.obj}

theorem argsD {a t : 𝒳 → V.obj} (j : DF 𝒞 a) (l : DF 𝒞 t) :
    DP 𝒞 (fun z => Args V U X b s (a z) (t z)) := by
  have n := (DN.read ((DF.const _ b).ev j)).next
  exact (DP.graph l n (DF.const _ _)).both (DP.every ((DP.mem (DF.here _) n.up).imp
    (DP.mem (l.up.ev (DF.here _)) ((profileD X s j.up).ev (DF.here _)))))

variable (T : Closure.Self V) (C : Cube T.H V.omega)

theorem planD {a h K : 𝒳 → V.obj} (i : DF 𝒞 a) (j : DF 𝒞 h) (l : DF 𝒞 K) :
    DP 𝒞 (fun z => Plan T C U X M b s d p (a z) (h z) (K z)) := by
  have n := DN.read ((DF.const _ b).ev i)
  unfold Plan
  apply DP.both (DP.graph l n.next (DF.const _ _))
  apply DP.both
  · apply DP.every
    exact (DP.mem (DF.here _) n.next.up).imp
      (FiniteForm.inputD ((profileD X s i.up).ev (DF.here _))
        ((profileD M s i.up).ev (DF.here _)) (l.up.ev (DF.here _)))
  apply DP.every
  apply DP.imp (argsD i.up (DF.here _))
  exact DP.eq (FiniteForm.runD C T.t (FiniteForm.feedD C l.up (DF.here _)) n.up).val
    ((j.up.ev ((DF.const _ d).ev i.up)).ev (((DF.const _ p).ev i.up).ev (DF.here _)))

theorem plans (c : V.Equinum (V.power V.omega) V.omegaTwo)
    (q : Diagram V A S U X M b s d p) (r : ∀ h, V.mem h J ↔ State T.H S U X M h) :
    ∃ P, ∀ a h, V.mem a A → V.mem h J →
      Plan T C U X M b s d p a h (V.ev P (V.ordered a h)) := by
  obtain ⟨R,g⟩ := V.defineRel (cross V A J)
    (Pool V V.omega (Pool V U T.H.carrier))
    (fun z K => Plan T C U X M b s d p (π₀ V z) (π₁ V z) K)
    (planD T C (fieldDF _ false DF.here1) (fieldDF _ true DF.here1) (DF.here _))
  obtain ⟨P,m,e⟩ := select g (by
    intro z u
    obtain ⟨a,h,i,j,rfl⟩ := (cross_spec V _ _ _).mp u
    rw [π₀_pair,π₁_pair]
    obtain ⟨k,t⟩ := plan T C c q i ((r _).mp j)
    exact ⟨k,pooled (V.omega_ord.1 _ (size V b a).next.nat) t.1,t⟩)
  refine ⟨P,fun a h i j => ?_⟩
  rw [ev_map m (pair_mem i j)]
  simpa only [π₀_pair,π₁_pair] using e _ (pair_mem i j)

end Network
end Interval
end IU1636.Relative
