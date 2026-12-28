import NetworkSelect1636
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

def put (V : ZFCModel.{0}) (b s P a i h j : V.obj) :=
  if V.mem i (size V b a).next.val ∧ j = src V s a i then V.ev (V.ev P (V.ordered a h)) i
  else V.ev h j

theorem putD {a i h j : 𝒳 → V.obj} {P : V.obj}
    (u : DF 𝒞 a) (v : DF 𝒞 i) (k : DF 𝒞 h) (l : DF 𝒞 j) :
    DF 𝒞 (fun z => put V b s P (a z) (i z) (h z) (j z)) :=
  branch ((DP.mem v.up (DN.read ((DF.const _ b).ev u.up)).next).both
    (DP.eq l.up (((DF.const _ s).ev u.up).ev v.up)))
    (((DF.const _ P).ev (u.ordered k)).ev v) (k.ev l)

def update (V : ZFCModel.{0}) (S b s P z h : V.obj) :=
  vec V S (put V b s P (π₀ V z) (π₁ V z) h)

theorem put_one (V : ZFCModel.{0}) (b s P a i h : V.obj) :
    InternalFn V (put V b s P a i h) :=
  fun l => putD (DF.const _ a) (DF.const _ i) (DF.const _ h) l

theorem updateD (V : ZFCModel.{0}) (S b s P : V.obj) : Binary V (update V S b s P) := by
  intro _ _ z h a k
  exact vectorsDF (φ:=fun t => put V b s P (π₀ V (z t)) (π₁ V (z t)) (h t))
    (fun _ => put_one _ _ _ _ _ _ _) (putD (fieldDF _ false a.up.up)
      (fieldDF _ true a.up.up) k.up.up (DF.here _))

variable {T : Closure.Self V} {C : Cube T.H V.omega} {P : V.obj}

theorem updated (r : Plan T C U X M b s d p a h (V.ev P (V.ordered a h)))
    (e : State T.H S U X M h) (i : V.obj) :
    State T.H S U X M (update V S b s P (V.ordered a i) h) ∧
    ∀ j, V.mem j S → V.ev (update V S b s P (V.ordered a i) h) j = put V b s P a i h j := by
  have w (j) (k : V.mem j S) :
      V.mem (put V b s P a i h j) (Pool V U T.H.carrier) ∧
      Input T.H (V.ev X j) (V.ev M j) (put V b s P a i h j) := by
    unfold put
    split
    · rename_i r₀
      obtain ⟨l,rfl⟩ := r₀
      have v := r.2.1 i l
      have y := V.omega_ord.1 _ (size V b a).next.nat _ l
      rw [at_profile _ y,at_profile _ y] at v
      exact ⟨ev_mem r.1 l,v⟩
    exact ⟨ev_mem e.1 k,e.2 j k⟩
  simp only [update,π₀_pair,π₁_pair]
  have v : InternalFn V (put V b s P a i h) := put_one V b s P a i h
  have m := vector (α:=put V b s P a i h) v (fun j k => (w j k).1)
  have l (j) (k : V.mem j S) := (ev_map m k).trans (value (α:=put V b s P a i h) v k)
  exact ⟨⟨m,fun j k => by rw [l j k]; exact (w j k).2⟩,l⟩

end Network
end Interval
end IU1636.Relative
