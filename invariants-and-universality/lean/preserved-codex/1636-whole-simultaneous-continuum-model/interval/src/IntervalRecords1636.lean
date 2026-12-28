import IntervalColors1636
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

def Record (V : ZFCModel.{0}) (D J S t : V.obj) :=
  let H := π₀ V t
  let L := arg V t
  ∃ F A, Colored V D J S F ∧ Pattern V H F A ∧
    V.ev A (V.ev J L) = res V t ∧
    ∀ i, V.mem i V.omegaOne → Good V H A (V.ev L i)

set_option maxHeartbeats 8000000 in
theorem recordsDP (V : ZFCModel.{0}) (D J : V.obj) : Bin V (Record V D J) := by
  unfold Record Colored Inside Pattern Uniform Within S3 Good Reflects R0 R1 arg res
  cells1634

theorem separation {F' A' : V.obj} (s : Horn V H)
    (r : Ladder V L) (u : V.mem k V.omegaTwo) (z : ∀ i, V.mem i V.omegaOne → V.mem (V.ev L i) k)
    (m : Pattern V H F A) (n : Pattern V H F' A')
    (e : V.ev A k = V.ev A' k)
    (v : ∀ i, V.mem i V.omegaOne → Good V H A (V.ev L i))
    (w : ∀ i, V.mem i V.omegaOne → Good V H A' (V.ev L i))
    (hi : V.mem i V.omegaOne)
    (zero : ∀ x, Inside V L i x → ¬ V.atPair F x k)
    (one : ∀ x, Inside V L i x → V.atPair F' x k) : False := by
  let γ := V.ev L (V.succ i)
  have l := successor (inf_one V) hi
  have c := (inf_two V).1.1
  have t : V.mem γ V.omegaTwo := ev_mem r.1.1 l
  have d : V.mem γ k := z _ l
  have b : V.mem (V.ev L i) γ := r.1.2 _ l _ ((V.mem_succ _ _).mpr (.inr rfl))
  obtain ⟨x,hx,p⟩ := (r.2 _ l).2 _ b
  have xk := c.2.1 _ u _ d _ hx
  have a := (m.2.1 _ _ u xk).1 (zero _ ⟨p,(V.mem_succ _ _).mpr (.inl hx)⟩)
  obtain ⟨y,hy,xy,q⟩ := (w _ l).2.1 _ _ ((v _ l).1 _ hx) hx ⟨k,u,xk,e ▸ a⟩
  have yk := c.2.1 _ u _ d _ hy
  have py := c.2.1 _ (c.1 _ t _ hy) _ xy _ p
  have f := (n.2.1 _ _ u yk).2 (one _ ⟨py,(V.mem_succ _ _).mpr (.inl hy)⟩)
  rw [←e] at f
  obtain ⟨j,hj,yj,g⟩ := (v _ l).2.2 _ _ ((w _ l).1 _ hy) hy ⟨k,u,yk,f⟩
  apply s _ _ _ _ q g f
  apply m.2.2 _ _ _ u (c.2.1 _ u _ d _ hj) (c.2.1 _ (c.1 _ t _ hj) _ yj _ xy)
  intro a ja ax
  have ag := Face.within_sub (ord_mem c t) hj _ ja
  rcases (V.mem_succ _ _).mp ax with xa|rfl
  · exact zero _ ⟨c.2.1 _ (c.1 _ t _ ag) _ xa _ p,(V.mem_succ _ _).mpr (.inl ag)⟩
  exact zero _ ⟨p,(V.mem_succ _ _).mpr (.inl ag)⟩

end Interval
end IU1636.Relative
