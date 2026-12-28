import InterpolationDirected1636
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
variable {g : V.obj}

def Pivot (P : Space s) (f i : V.obj) := ∃ U, Sub P U ∧
  (∀ j, V.mem j i → V.mem (V.ev f j) U) ∧ ¬ V.mem (V.ev f i) U

theorem pivots (P : Space s) (f I : V.obj) :
    ∃ J, ∀ i, V.mem i J ↔ V.mem i I ∧ Pivot P f i := by
  apply V.defineSet
  unfold Pivot
  apply DP.some
  apply DP.both (subDP P (DF.here _))
  cells1634

def Spans (P : Space s) (J f : V.obj) :=
  ∀ U, Sub P U → (∀ j, V.mem j J → V.mem (V.ev f j) U) → V.sub P.X U

theorem pivot_span (o : V.Ordinal I) (j : ∀ i, V.mem i J ↔ V.mem i I ∧ Pivot P f i)
    (U : V.obj) (h : Sub P U) (m : ∀ i, V.mem i J → V.mem (V.ev f i) U) :
    ∀ i, V.mem i I → V.mem (V.ev f i) U := by
  refine IU16410.Construct.induct (fun i => V.mem (V.ev f i) U) (by cells1634) o.1 ?_
  intro i a p
  by_contra n
  exact n (m _ ((j _).mpr ⟨a,U,h,p,n⟩))

theorem pivot_fresh (b : V.Map g J Q.X)
    (h : Pivot P f i) (y : V.obj) : ¬Hull P Q J f g i (V.ev f i) y := by
  obtain ⟨U,u,e,n⟩ := h
  have t : Stable P Q (fun x y => V.mem x U ∧ V.mem y Q.X) :=
    ⟨fun _ _ p => ⟨u.1 _ p.1,p.2⟩,⟨u.2.1,Q.zero⟩,
    fun _ _ _ _ p q => ⟨u.2.2.1 p.1 q.1,Q.add p.2 q.2⟩,
    fun _ _ _ m p => ⟨u.2.2.2 _ _ m p.1,Q.smul m p.2⟩⟩
  intro p
  exact n (p.le (fun u v => (DP.mem u (DF.const _ _)).both (DP.mem v (DF.const _ _))) t
    (fun _ m k => ⟨e _ m,ev_mem b k⟩)).1

theorem safe_step (a : V.Map f I P.X) (b : V.Map g J Q.X) (l : V.sub J I)
    (j : ∀ i, V.mem i J → Pivot P f i)
    (n : Safe P Q (Hull P Q J f g i)) : Safe P Q (Hull P Q J f g (V.succ i)) := by
  have d : Internal2 V (Hull P Q J f g i) := hullDP P Q J f g (DF.const _ _)
  have h := Hull.stable (i:=i) P Q a b l
  intro y p
  by_cases m : V.mem i J
  · have u := ev_mem a (l _ m)
    have v := ev_mem b m
    refine n.extend h u v (pivot_fresh b (j _ m)) _ (p.le (extendDP P Q _ _ d) (h.extend u v) ?_)
    intro z q w
    rcases (V.mem_succ _ _).mp q with r|rfl
    · exact h.previous u v (Hull.seeds _ _ _ _ _ _ _ r w)
    exact h.next u v
  apply n _ (p.le d h ?_)
  intro z q w
  rcases (V.mem_succ _ _).mp q with r|rfl
  · exact Hull.seeds _ _ _ _ _ _ _ r w
  exact (m w).elim

theorem safe_hull (o : V.Ordinal I) (a : V.Map f I P.X) (b : V.Map g J Q.X) (l : V.sub J I)
    (j : ∀ i, V.mem i J → Pivot P f i) : Safe P Q (Hull P Q J f g I) := by
  apply safe_union o a b l
  refine IU16410.Construct.induct (fun i => Safe P Q (Hull P Q J f g (V.succ i))) ?_ o.1 ?_
  · unfold Safe
    apply DP.every
    exact (hullDP P Q J f g (DF.input _).up.succ (DF.const _ _) (DF.here _)).imp
      (DP.eq (DF.here _) (DF.const _ _))
  intro i m ih
  exact safe_step a b l j (safe_union (ord_mem o m) a b l ih)

end Interpolation
end Interval
end IU1636.Relative
