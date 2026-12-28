import PaletteCountable1636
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
namespace Palette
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
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier} {P₃ : Presentation V D'.carrier}
variable {φ : V.obj → Point G} {ψ' : V.obj → Point H}

theorem switch (a : Family V Z A) (u : V.AtMost X V.omega)
    (s : P'.Plot Z A α) (d : Binary V δ)
    (k : ∀ i, V.mem i X → Q'.Plot Z A (δ i)) :
    Q'.Plot Z A (fun t => δ (α t) t) := by
  refine ⟨fun t => d (s.1 t) t,fun t h => (k _ (s.2.1 _ h)).2.1 t h,?_⟩
  intro j b
  have e := a.some (L₀:=fun i t => α t = i ∧ V.mem j (Q'.put (δ i t))) u
    (fun i t => (DP.eq (s.1 t) i).both (DP.mem (DF.const _ _) (Q'.encode (d i t))))
    (fun _ g => a.both (P'.equal_plot a s (P'.const a g)) ((k _ g).2.2 j b))
  refine e.congr ?_
  intro t h
  constructor
  · rintro ⟨_,_,rfl,w⟩
    exact w
  exact fun w => ⟨_,s.2.1 _ h,rfl,w⟩

theorem discrete (a : V.AtMost X V.omega) (u : Family V Z A) (s : P'.Plot Z A α)
    (d : InternalFn V β) (g : ∀ x, V.mem x X → V.mem (β x) Y) (Q' : Presentation V Y) :
    Q'.Plot Z A (fun t => β (α t)) :=
  switch (δ:=fun i _ => β i) u a s (fun i _ => d i) (fun _ e => Q'.const u (g _ e))

theorem law (u : V.AtMost G.carrier V.omega) (P₁ : Presentation V G.carrier) : Law P₁ := by
  constructor
  · intro Z A x y a h k
    have e := ordered _ _ a h k
    have l := product_low (cross_spec V _ _) (omegaInf V) u u
    let b (p) := (Point.read G (π₀ V p) * Point.read G (π₁ V p)).v
    have f : InternalFn V b := fun t =>
      ((DG.read (fieldDF _ false t)).mul (DG.read (fieldDF _ true t))).val
    have d := discrete (β:=b) l a e f (fun _ _ => Point.mem _) P₁
    simpa only [Sample,b,π₀_pair,π₁_pair,Point.read_v] using d
  intro Z A x a h
  have d := discrete (β:=fun t => ((Point.read G t)⁻¹).v) u a h
    (fun t => (DG.read t).inv.val) (fun _ _ => Point.mem _) P₁
  simpa only [Sample,Point.read_v] using d
end Palette
end Interval
end IU1636.Relative
