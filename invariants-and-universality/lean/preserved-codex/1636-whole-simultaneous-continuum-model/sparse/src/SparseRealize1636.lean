import SparseExport1636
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
namespace Sparse
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts
open IU16410 (FiniteSet)
open IU16410.Construct (sep sep_df sep_iff)
variable {P' : Presentation V X} {g h : V.obj}
open Exponents
variable {G H D' : GroupCode V} {C' : Cube G I}
variable {x' y' : Point G} {Q' : Presentation V I}
variable {u' v' : V.obj → Point G}
variable {P'' : Presentation V G.carrier}

structure Realization (P : Presentation V G.carrier) where
  R : V.obj
  M : V.obj
  J : V.obj
  domain : Represents P R
  std : Standard V.toSets R P.K
  table : Table V.toSets R R P.K P.K M
  inv : Discrete.Unary V.toSets R P.K J
  times : ∀ x y : Point G, V.productAt M (P.put x.v) (P.put y.v) = P.put (x*y).v
  neg : ∀ x : Point G, V.app J (P.put x.v) = P.put (x⁻¹).v

namespace Realization
variable (r' : Realization P'')

theorem along (a : V.mem x r'.R) : ∃ u : Point G, P''.put u.v = x := by
  obtain ⟨y,h,e⟩ := (r'.domain _).mp a
  exact ⟨⟨_,h⟩,e⟩

theorem group :
    Conjugation.GroupOn V.toSets r'.R r'.M (P''.put G.id) r'.J := by
  refine ⟨r'.table.1,r'.inv.1,(r'.domain _).mpr ⟨_,G.unit_mem,rfl⟩,?_,?_,?_⟩
  · intro x y z a b c
    obtain ⟨x,rfl⟩ := r'.along a
    obtain ⟨y,rfl⟩ := r'.along b
    obtain ⟨z,rfl⟩ := r'.along c
    simp only [r'.times,mul_assoc]
  · intro x a
    obtain ⟨x,rfl⟩ := r'.along a
    exact ⟨(r'.times 1 x).trans (by rw [one_mul]),(r'.times x 1).trans (by rw [mul_one])⟩
  intro x a
  obtain ⟨x,rfl⟩ := r'.along a
  rw [r'.neg,r'.times,r'.times,inv_mul_cancel,mul_inv_cancel]
  exact ⟨rfl,rfl⟩

theorem abelian (b : Abelian G) :
    Discrete.StandardAbelian V.toSets r'.R r'.M (P''.put G.id) r'.J P''.K := by
  refine ⟨r'.group,?_,r'.std,r'.inv,r'.table.2⟩
  intro x y a c
  obtain ⟨x,rfl⟩ := r'.along a
  obtain ⟨y,rfl⟩ := r'.along c
  rw [r'.times,r'.times,b x y]
end Realization

theorem realize (l : Law P'') : Nonempty (Realization P'') := by
  obtain ⟨R,r,w⟩ := P''.range
  obtain ⟨M,m,a⟩ := l.product w
  obtain ⟨J,j,b⟩ := l.unary w
  exact ⟨⟨_,_,_,w,r,m,j,a,b⟩⟩
end Sparse
end Interval
end IU1636.Relative
