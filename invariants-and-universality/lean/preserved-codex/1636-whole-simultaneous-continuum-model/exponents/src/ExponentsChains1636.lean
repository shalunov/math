import ExponentsPeriod1636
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
namespace Exponents
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' : Point G} {i' j' k' l' : V.N}
variable {R' S' : Point G → Point H → Prop} {u' v' z' : Point H}
variable {base valid clean : Point G → Point H → Prop}

def Good (base valid clean R : Point G → Point H → Prop) :=
  Plane R ∧ Single R ∧ (∀ x y, base x y → R x y) ∧ (∀ x y, R x y → valid x y) ∧
    ∀ x y, R x y → ∀ z, ¬Defined R z → clean z y

theorem good_dp (b : Formula base) (v : Formula valid) (c : Formula clean) :
    DP (singleC V) (fun t => Good base valid clean (CodeGraph G H t)) := by
  unfold Good Plane Single Defined CodeGraph
  apply DP.both
  · expo1636
  apply DP.both
  · expo1636
  apply DP.both
  · apply IU16410.DP.allG
    apply IU16410.DP.allG
    exact (b (by expo1636) (by expo1636)).imp (by expo1636)
  apply DP.both
  · apply IU16410.DP.allG
    apply IU16410.DP.allG
    exact DP.imp (by expo1636) (v (by expo1636) (by expo1636))
  apply IU16410.DP.allG
  apply IU16410.DP.allG
  apply DP.imp (by expo1636)
  apply IU16410.DP.allG
  exact DP.imp (by expo1636) (c (by expo1636) (by expo1636))

def MaxGraph (base valid clean R : Point G → Point H → Prop) :=
  Formula R ∧ Good base valid clean R ∧
    ∀ S, Formula S → Good base valid clean S → (∀ x y, R x y → S x y) → ∀ x y, S x y → R x y

theorem maximum_graph (b : Formula base) (v : Formula valid) (c : Formula clean)
    (a : Good base valid clean base) :
    ∃ R, MaxGraph base valid clean R := by
  let D := cross V G.carrier H.carrier
  obtain ⟨A,d⟩ := V.defineSet (V.power D) _ (good_dp b v c)
  obtain ⟨L,s,w,z⟩ := maximal (R:=fun x y => V.sub x y ∨ V.sub y x) A
    (by cells1634) (fun _ _ _ _ e => Or.symm e)
  have ok (l) (h : V.mem l L) : Good base valid clean (CodeGraph G H l) :=
    ((d _).mp (s _ h)).2
  have sub (l) (h : V.mem l L) : V.sub l D :=
    (V.laws.power_spec _ _).mp ((d _).mp (s _ h)).1
  have inc {r} (t) (e : V.sub t D) (p : ∀ x y, CodeGraph G H t x y → CodeGraph G H r x y) :
      V.sub t r := by
    intro u m
    obtain ⟨x,y,hx,hy,f⟩ := (cross_spec V _ _ _).mp (e _ m)
    subst u
    exact p ⟨x,hx⟩ ⟨y,hy⟩ m
  have startGraph : ∃ t, V.mem t L := by
    obtain ⟨q,g,u⟩ := b.encode
    have j : Good base valid clean (CodeGraph G H q) := by rw [←u];exact a
    refine ⟨q,z q ((d _).mpr ⟨(V.laws.power_spec _ _).mpr g,j⟩) ?_⟩
    intro l h
    left
    apply inc q g
    rw [←u]
    exact (ok l h).2.2.1
  let T := CodeGraph G H (V.sUnion L)
  have spec (x y) : T x y ↔ ∃ l, V.mem l L ∧ CodeGraph G H l x y := V.laws.union_spec _ _
  have lift (l) (h : V.mem l L) (x y) (f : CodeGraph G H l x y) : T x y :=
    (spec _ _).mpr ⟨l,h,f⟩
  obtain ⟨q,m⟩ := startGraph
  refine ⟨T,code_formula _ _ _,⟨⟨lift q m _ _ (ok q m).1.1,?_,?_⟩,?_,?_,?_,?_⟩,?_⟩
  · intro x y u v p r
    obtain ⟨i,hi,f⟩ := (spec _ _).mp p
    obtain ⟨j,hj,g⟩ := (spec _ _).mp r
    have t : V.sub i j ∨ V.sub j i := by
      by_cases e : i=j
      · subst i;exact .inl (fun _ h => h)
      exact w i j hi hj e
    rcases t with t|t
    · exact lift j hj _ _ ((ok j hj).1.2.1 _ _ _ _ (t _ f) g)
    exact lift i hi _ _ ((ok i hi).1.2.1 _ _ _ _ f (t _ g))
  · intro x y h
    obtain ⟨i,l,g⟩ := (spec _ _).mp h
    exact lift i l _ _ ((ok i l).1.2.2 _ _ g)
  · intro y h
    obtain ⟨i,l,g⟩ := (spec _ _).mp h
    exact (ok i l).2.1 _ g
  · exact fun x y h => lift q m _ _ ((ok q m).2.2.1 x y h)
  · intro x y h
    obtain ⟨i,l,g⟩ := (spec _ _).mp h
    exact (ok i l).2.2.2.1 _ _ g
  · intro x y h u n
    obtain ⟨i,l,g⟩ := (spec _ _).mp h
    exact (ok i l).2.2.2.2 _ _ g u fun ⟨k,p⟩ => n ⟨k,lift i l _ _ p⟩
  intro S j h e
  obtain ⟨r,t,rfl⟩ := j.encode
  have g := z r ((d _).mpr ⟨(V.laws.power_spec _ _).mpr t,h⟩)
    (fun i u => .inr (inc i (sub i u) (fun x y p => e _ _ (lift i u _ _ p))))
  exact lift r g

end Exponents
end Interval
end IU1636.Relative
