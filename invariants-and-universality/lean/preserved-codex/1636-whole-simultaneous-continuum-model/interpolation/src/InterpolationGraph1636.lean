import InterpolationSpace1636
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
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Interpolation
open Multiplication Language Expansion
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
variable {s : Scalars V} {P Q T' : Space s} {ρ σ : V.obj → V.obj → Prop}
  {u' v' w' : V.obj} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}

def Stable (P Q : Space s) (ρ : V.obj → V.obj → Prop) :=
  (∀ x y, ρ x y → V.mem x P.X ∧ V.mem y Q.X) ∧
  ρ P.O Q.O ∧
  (∀ x y u v, ρ x y → ρ u v → ρ (P.plus x u) (Q.plus y v)) ∧
  ∀ a x y, V.mem a s.base → ρ x y → ρ (P.scale a x) (Q.scale a y)

def Safe (P Q : Space s) (ρ : V.obj → V.obj → Prop) := ∀ y, ρ P.O y → y = Q.O

theorem stableDP {c : 𝒳 → V.obj} (P Q : Space s) (h : DF 𝒞 c) :
    DP 𝒞 (fun t => Stable P Q (V.atPair (c t))) := by
  unfold Stable
  apply DP.both
  · exact .every (.every ((DP.atPair h.up.up DF.here1 (DF.here _)).imp
      ((DP.mem DF.here1 (DF.const _ _)).both (DP.mem (DF.here _) (DF.const _ _)))))
  apply DP.both (DP.atPair h (DF.const _ _) (DF.const _ _))
  apply DP.both
  · apply DP.every; apply DP.every; apply DP.every; apply DP.every
    exact (DP.atPair h.up.up.up.up DF.here1.up.up DF.here1.up).imp
      ((DP.atPair h.up.up.up.up DF.here1 (DF.here _)).imp
      (DP.atPair h.up.up.up.up (P.dp DF.here1.up.up DF.here1) (Q.dp DF.here1.up (DF.here _))))
  apply DP.every; apply DP.every; apply DP.every
  exact (DP.mem DF.here1.up (DF.const _ _)).imp ((DP.atPair h.up.up.up DF.here1 (DF.here _)).imp
    (DP.atPair h.up.up.up (P.ds DF.here1.up DF.here1) (Q.ds DF.here1.up (DF.here _))))

theorem Stable.code (a : Stable P Q ρ) (h : Internal2 V ρ) :
    ∃ r, V.atPair r = ρ := by
  obtain ⟨r,e⟩ := V.defineRel P.X Q.X ρ (h DF.here1 (DF.here _))
  refine ⟨r,funext fun x => funext fun y => propext ⟨fun p => ?_,fun p => ?_⟩⟩
  · obtain ⟨u,v,c,d,t⟩ := e.1 _ p
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) t
    exact (e.2 _ _ c d).mp p
  exact (e.2 _ _ (a.1 _ _ p).1 (a.1 _ _ p).2).mpr p

theorem Safe.unique (h : Safe P Q ρ) (a : Stable P Q ρ) (p : ρ x y) (q : ρ x z) : y = z := by
  obtain ⟨c,d⟩ := a.1 _ _ p
  obtain ⟨b,k,w⟩ := s.neg s.one
  have u := P.sum s.one k c
  rw [w,P.unit c,P.zs c] at u
  have e : Q.plus y (Q.scale b z) = Q.O := h _ (u ▸ a.2.2.1 _ _ _ _ p (a.2.2.2 _ _ _ k q))
  have v := (a.1 _ _ q).2
  have l := Q.sum s.one k v
  rw [w,Q.unit v,Q.zs v] at l
  apply Q.cancel (Q.smul k v) d v
  rw [Q.comm (Q.smul k v) d,e,Q.comm (Q.smul k v) v,l]

end Interpolation
end Interval
end IU1636.Relative
