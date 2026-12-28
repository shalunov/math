import HeisenbergStages1636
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

namespace Stage
variable (s' : Stage V)
include s'

theorem derived (l : 0 < n') : Universal (fun G : GroupCode V => Derived G n') := by
  obtain ⟨Q,a,p⟩ := s'.presentation
  obtain ⟨H,⟨r⟩⟩ := Cosets.restrict (s'.A.scope s'.a n')
  obtain ⟨P,h⟩ := subchart a (p n') r
  refine ⟨H,P,h,sub_two r (s'.A.two s'.d s'.a),
    sub_derived r (fun x e y => s'.A.inside s'.d s'.a x y e),?_⟩
  intro G cl z t
  obtain ⟨q,i,b⟩ := s'.emb G cl z n' l t
  exact into_sub r q i (b n' t)

theorem exponent (l : 0 < n') : Universal (fun G : GroupCode V => Exponent G n') := by
  obtain ⟨m,e⟩ := choose_two n'
  obtain ⟨Q,a,p⟩ := s'.presentation
  obtain ⟨H,⟨r⟩⟩ := Cosets.restrict (s'.A.limited s'.d s'.a e)
  obtain ⟨P,h⟩ := subchart a (both_sets (B:=fun x => power x n' = 1) (p m) (fun d x => power_test a d x n')) r
  refine ⟨H,P,h,sub_two r (s'.A.two s'.d s'.a),s'.sub_exponent r,?_⟩
  intro G cl z t
  obtain ⟨q,i,b⟩ := s'.emb G cl z n' l (derived_of_exponent t)
  refine into_sub r q i ?_
  intro x
  exact ⟨b m (consequence cl t e) x,by rw [←q.pow,t,q.one]⟩

theorem bounded : ∃ (H : GroupCode V) (Q : Presentation V H.carrier), Law Q ∧ Two H ∧
    ∀ G : GroupCode V, Two G → V.AtMost G.carrier V.omegaTwo → ∀ n : V.N, 0 < n →
      Derived G n → Contains H G := by
  obtain ⟨Q,a,_⟩ := s'.presentation
  refine ⟨_,Q,a,s'.A.two s'.d s'.a,?_⟩
  intro G cl z n l t
  obtain ⟨q,i,_⟩ := s'.emb G cl z n l t
  exact ⟨q,i⟩
end Stage

end Heisenberg
end Interval
end IU1636.Relative
