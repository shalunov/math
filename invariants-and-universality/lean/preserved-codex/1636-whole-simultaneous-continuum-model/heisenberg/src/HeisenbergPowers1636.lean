import HeisenbergEmbedding1636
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

def ChooseTwo (n m : V.N) := m + m + n = n * n

theorem advance (e : ChooseTwo n' j') : ChooseTwo n'.next (j' + n') := by
  unfold ChooseTwo at *
  rw [N.step,mul_add,add_mul,mul_one,one_mul,←e]
  ac_rfl

theorem unique (h : ChooseTwo n' i') (l : ChooseTwo n' j') : i'=j' := by
  have e : i' + i' = j' + j' := add_right_cancel (h.trans l.symm)
  rcases lt_trichotomy i' j' with u|u|u
  · exact ((add_lt_add u u).ne e).elim
  · exact u
  exact ((add_lt_add u u).ne e.symm).elim

theorem choose_two (n : V.N) : ∃ k, ChooseTwo n k := by
  refine N.ind (P:=fun j => ∃ k, ChooseTwo j k) (by unfold ChooseTwo;expo1636)
    ⟨0,by simp [ChooseTwo]⟩ ?_ n
  rintro _ ⟨_,e⟩
  exact ⟨_,advance e⟩

theorem comm_power (cl : Two G) (x y : Point G) (n : V.N) :
    ⁅power x n,y⁆ = power ⁅x,y⁆ n := by
  let s := groupLayer cl
  let l : Arrow G G := ⟨fun z => s.br z y,fun h => s.df h (DG.const _ _),
    fun _ _ => s.left _ _ _⟩
  exact l.pow x n

theorem step_pair (cl : Two G) (x y : Point G) (n k : V.N)
    (e : power (x*y) n = power x n * power y n * power ⁅y,x⁆ k) :
    power (x*y) n.next = power x n.next * power y n.next * power ⁅y,x⁆ (k+n) := by
  have c (u) (m : V.N) : power ⁅y,x⁆ m * u = u * power ⁅y,x⁆ m :=
    Exponents.comm ((central_of_class_two cl).small y x u) _
  have b : power y n * x = x * power y n * power ⁅y,x⁆ n := by
    rw [←c,←comm_power cl,commutatorElement_def]
    group
  rw [step,e,step,step,Exponents.add,mul_assoc _ (power ⁅y,x⁆ k),c,←mul_assoc,
    mul_assoc (power x n),←mul_assoc (power y n),b,mul_assoc _ (power ⁅y,x⁆ n),c]
  simp only [mul_assoc]
  rw [c _ n]

theorem powers (cl : Two G) (x y : Point G) (e : ChooseTwo n' j') :
    power (x*y) n' = power x n' * power y n' * power ⁅y,x⁆ j' := by
  have a (n : V.N) : ∃ k, ChooseTwo n k ∧
      power (x*y) n = power x n * power y n * power ⁅y,x⁆ k := by
    refine N.ind (P:=fun i => ∃ k, ChooseTwo i k ∧
      power (x*y) i = power x i * power y i * power ⁅y,x⁆ k)
      (by unfold ChooseTwo;expo1636) ⟨0,by simp [ChooseTwo]⟩ ?_ n
    rintro i ⟨k,m,h⟩
    exact ⟨_,advance m,step_pair cl x y i k h⟩
  obtain ⟨k,h,t⟩ := a n'
  rwa [unique e h]

theorem consequence (cl : Two G) (b : Exponent G n') (e : ChooseTwo n' j') : Derived G j' := by
  intro x y
  have h := powers cl y x e
  rw [b,b,b,one_mul,one_mul] at h
  exact h.symm

end Heisenberg
end Interval
end IU1636.Relative
