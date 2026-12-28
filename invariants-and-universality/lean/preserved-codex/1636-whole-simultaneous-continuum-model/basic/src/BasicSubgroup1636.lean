import BasicSplit1636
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
namespace Basic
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
  {P₃ : Presentation V D'.carrier} {g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}
open TorsionPairs (Tor All tor)
variable {x y z : Point G} {i j n m : V.N}
variable {K : Point G → Prop}

structure System (G : GroupCode V) where
  I : V.obj
  sub : V.sub I G.carrier
  independent : Independent (part G I)
  pure : Pure (whole G) (Hull (part G I))
  dense : ∀ n : V.N, 0 < n → ∀ x, Layer (Hull (part G I)) n x

theorem basic (g : Abelian G) (s : All G) : Nonempty (System G) := by
  obtain ⟨I,u,_,⟨h,v⟩,w⟩ := bounded_max (all_group G)
  have l := hull_group (partD G I)
  refine ⟨⟨I,u,h,v,?_⟩⟩
  intro n a x
  by_contra i
  obtain ⟨d,b⟩ := prime l ⟨n,a,x,i⟩
  obtain ⟨C⟩ := circle V
  obtain ⟨y,f,q,e⟩ := split C g l s v b
  obtain ⟨m,p,t⟩ := s y
  obtain ⟨J,j,z⟩ := Definable.code (B':=Insert (part G I) y) (insertD (partD G I) y)
  have c : By (whole G) J := by
    unfold By
    rw [←z]
    refine ⟨e.independent g (partD G I) h p t,?_⟩
    rw [insert_hull g (partD G I) p t]
    exact e.pure g (all_group G) True.intro v
  have r := w J j (fun _ _ => True.intro) c
  rw [←z] at r
  exact f (seed (r (fun _ k => .inl k) _ (.inr rfl)))

namespace System
variable (L : System G)

theorem subgroup : Cyclic.Group (Hull (part G L.I)) := hull_group (partD _ _)

theorem quotient (g : Abelian G) :
    ∃ (H : GroupCode V) (_ : Cosets.Quot (Hull (part G L.I)) H), Abelian H ∧ Divisible H := by
  obtain ⟨H,_,⟨q⟩⟩ := (Essential.normal g L.subgroup).quotient
  refine ⟨H,q,?_,?_⟩
  · intro x y
    obtain ⟨x,rfl⟩ := q.onto x
    obtain ⟨y,rfl⟩ := q.onto y
    rw [←q.times,←q.times,g]
  intro n a y
  obtain ⟨x,rfl⟩ := q.onto y
  obtain ⟨z,b⟩ := L.dense _ a x
  exact ⟨_,(q.toArrow.pow z n).symm.trans ((q.eq_iff x _).mpr b).symm⟩

theorem approximate (a : 0 < n) (x : Point G) :
    ∃ y, Hull (part G L.I) y ∧ ∃ z, x = y * power z n := by
  obtain ⟨z,b⟩ := L.dense _ a x
  exact ⟨_,b,z,(inv_mul_cancel_right _ _).symm⟩
end System
end Basic
end Interval
end IU1636.Relative
