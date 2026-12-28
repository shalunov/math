import DiscreteGroup1636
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
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E u w z n m d e : V.obj}
namespace Discrete
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
open BorelHosts (Family Event)
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {D' : Tree V} {T' : Circle V}
variable {g h v R' S' : V.obj}

structure Words (V : ZFCModel.{0}) (A : V.obj) where
  W : V.obj
  small : V.AtMost W V.omega
  push : V.obj → V.obj → V.obj
  dp : Binary V push
  nil : V.mem V.empty W
  cons : ∀ ⦃a x⦄, V.mem a A → V.mem x W → V.mem (push a x) W
  ne : ∀ a x, push a x ≠ V.empty
  inj : ∀ ⦃a b x y⦄, V.mem a A → V.mem b A → V.mem x W → V.mem y W →
    push a x = push b y → a = b ∧ x = y
  ind : ∀ (P : V.obj → Prop), DP (singleC V) P → P V.empty →
    (∀ a x, V.mem a A → V.mem x W → P x → P (push a x)) → ∀ x, V.mem x W → P x

theorem words (u : V.AtMost A V.omega) : Nonempty (Words V A) := by
  obtain ⟨f,m,j⟩ := product_low (cross_spec V _ _) (omegaInf V) u (V.refl_bound _)
  let p (a x : V.obj) := V.succ (V.ev f (V.ordered a x))
  let C (L : V.obj) := V.mem V.empty L ∧
    ∀ a x, V.mem a A → V.mem x L → V.mem (p a x) L
  obtain ⟨W,w⟩ := V.defineSet V.omega (fun x => ∀ L, C L → V.mem x L)
    (by unfold C p;cells1634)
  have s : V.sub W V.omega := fun _ t => ((w _).mp t).1
  have d (a x) (h : V.mem a A) (k : V.mem x W) : V.mem (p a x) W :=
    (w _).mpr ⟨V.laws.infinity.1.2 _ (ev_mem m (pair_mem h (s _ k))),
      fun L v => v.2 _ _ h (((w _).mp k).2 L v)⟩
  have z : V.mem V.empty W := (w _).mpr ⟨V.laws.infinity.1.1,fun _ v => v.1⟩
  refine ⟨W,sub_bound s,p,?_,z,fun _ _ => d _ _,fun _ _ => V.succ_ne _,?_,?_⟩
  · intro _ _ _ _ a b
    exact ((DF.const _ f).ev (a.ordered b)).succ
  · intro a b x y h k t l e
    have r := pair_mem h (s _ t)
    have v := pair_mem k (s _ l)
    exact ordered_inj (M:=V) (ev_inj m j r v (V.succ_inj (ev_mem m r) (ev_mem m v) e))
  intro P dp n c x b
  obtain ⟨L,l⟩ := V.defineSet W P dp
  have q : C L := by
    refine ⟨(l _).mpr ⟨z,n⟩,fun a y e g => ?_⟩
    obtain ⟨r,t⟩ := (l _).mp g
    exact (l _).mpr ⟨d _ _ e r,c _ _ e r t⟩
  exact ((l _).mp (((w _).mp b).2 L q)).2

end Discrete
end Interval
end IU1636.Relative
