import HeisenbergSubchart1636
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
namespace Heisenberg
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
open Cyclic
variable {C : Circle V} {n' j' : V.N}
variable {x' y' : Point G} {z' : Point H}  {i' k' : V.N}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
  {P₃ : Presentation V D'.carrier} {N g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {A' : Twist b'} {K' : Point G → Prop} {c' : Character K' D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}

structure Stage (V : ZFCModel.{0}) where
  G : GroupCode V
  D : GroupCode V
  b : Bilinear G G D
  a : Abelian G
  d : Abelian D
  R : Presentation V G.carrier
  S : Presentation V D.carrier
  l : Law R
  k : Law S
  test : b.Borel R R S
  A : Twist b
  emb : ∀ H : GroupCode V, Two H → V.AtMost H.carrier V.omegaTwo →
    ∀ n : V.N, 0 < n → Derived H n →
      ∃ q : Arrow H A.H, Function.Injective q.val ∧
        ∀ i, Derived H i → ∀ x, A.Scope i (q.val x)

theorem stage (c : V.Equinum (V.power V.omega) V.omegaTwo) (d : Displays V) :
    Nonempty (Stage V) := by
  obtain ⟨D,P,a,v,l,u⟩ := Palette.divisible_output V
  have r : Receives D := fun _ g h => u _ g (IU16410.ZFCModel.trans h (sym_bound c))
  obtain ⟨H,Q,w,g,m,h,p⟩ := Summands.host d a l
  obtain ⟨A⟩ := twist (null H H) g
  obtain ⟨B⟩ := twist (entry A w) a
  obtain ⟨R,k,e⟩ := chart A m m (null_borel _ _)
  have t : (entry A w).Borel R R P := by
    intro Z S x y a i j
    exact h a (Law.read (Charts.fst _ _ a (e.mp i))) (Law.read (Charts.snd _ _ a (e.mp j)))
  refine ⟨⟨_,_,_,swap A g g,a,R,P,k,l,t,B,?_⟩⟩
  intro G cl z n j f
  obtain ⟨i⟩ := embedding a v r (sym_bound c) p B cl z j f
  exact ⟨i.q,i.inj,fun _ y => i.scope y⟩

def Contains (H G : GroupCode V) := ∃ q : Arrow G H, Function.Injective q.val

def Universal (p : GroupCode V → Prop) :=
  ∃ (H : GroupCode V) (Q : Presentation V H.carrier), Law Q ∧ Two H ∧ p H ∧
    ∀ G : GroupCode V, Two G → V.AtMost G.carrier V.omegaTwo → p G → Contains H G

namespace Stage
variable (s' : Stage V)
theorem presentation :
    ∃ Q : Presentation V s'.A.H.carrier, Law Q ∧ ∀ n, BorelSet Q (s'.A.Scope n) := by
  obtain ⟨Q,l,e⟩ := chart s'.A s'.l s'.k s'.test
  refine ⟨Q,l,?_⟩
  intro n Z A α a h
  exact power_test s'.l a (Law.read (Charts.fst _ _ a (e.mp h))) n

theorem sub_exponent {H : GroupCode V} {m : V.N}
    (r : Restriction (s'.A.Limited n' m) H) : Exponent H n' := by
  intro x
  apply r.inj
  rw [r.toArrow.pow,r.toArrow.one]
  exact (r.mem x).2
end Stage

end Heisenberg
end Interval
end IU1636.Relative
