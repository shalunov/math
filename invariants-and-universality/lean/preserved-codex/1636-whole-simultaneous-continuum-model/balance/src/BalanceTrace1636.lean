import DerivationRelative1636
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
namespace Balance
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
open IU16410.Construct (successor_ord)
variable {G : GroupCode V} {α β γ : V.obj → Point G} {p' q' : Point G}

/-- An ordinal trace has values at cuts, including the right endpoint. At
each nonempty cut it agrees with all sufficiently late one-step updates. -/
def Tail (V : ZFCModel.{0}) (i : V.obj) (P : V.obj → Prop) :=
  ∃ r, V.mem r i ∧ ∀ j, V.mem j i → ¬V.mem j r → P j

theorem common {P Q : V.obj → Prop} (o : V.Ordinal i)
    (a : Tail V i P) (b : Tail V i Q) : Tail V i (fun j => P j ∧ Q j) := by
  obtain ⟨r,h,p⟩ := a
  obtain ⟨s,k,q⟩ := b
  rcases o.2.2 _ _ h k with rfl|e|e
  · exact ⟨_,k,fun _ x n => ⟨p _ x n,q _ x n⟩⟩
  · exact ⟨_,k,fun _ x n => ⟨p _ x (fun z => n (o.2.1 _ k _ e _ z)),q _ x n⟩⟩
  exact ⟨_,h,fun _ x n => ⟨p _ x n,q _ x (fun z => n (o.2.1 _ h _ e _ z))⟩⟩

theorem witness {P : V.obj → Prop} (a : Tail V i P) : ∃ j, V.mem j i ∧ P j := by
  obtain ⟨r,h,p⟩ := a
  exact ⟨_,h,p _ h (IU16410.not_self V _)⟩

theorem cut (V : ZFCModel.{0}) : V.Ordinal (V.succ V.omegaTwo) :=
  successor_ord (inf_two V).1.1

theorem end_mem (V : ZFCModel.{0}) : V.mem V.omegaTwo (V.succ V.omegaTwo) :=
  (V.mem_succ _ _).mpr (.inr rfl)

theorem prior (h : V.mem i (V.succ V.omegaTwo)) (k : V.mem j i) : V.mem j V.omegaTwo := by
  rcases (V.mem_succ _ _).mp h with p|p
  · exact (inf_two V).1.1.1 _ p _ k
  exact p ▸ k

abbrev seen (G : GroupCode V) (S i : V.obj) := Point.read G (V.ev S i)

def Trace (C : Point G → Prop) (α β : V.obj → Point G) (p : Point G) :=
  β V.empty = 1 ∧ β V.omegaTwo = p ∧
  ∀ i, V.mem i (V.succ V.omegaTwo) → C (β i) ∧
    (i ≠ V.empty → Tail V i (fun j => β i = β j * α j))

def Sum (C : Point G → Prop) (α : V.obj → Point G) (p : Point G) :=
  ∃ S, Trace C α (seen G S) p

variable {C : Point G → Prop}

theorem certify (d : DG (singleC V) β) (h : Trace C α β p') : Sum C α p' := by
  obtain ⟨S,_,u⟩ := V.func (V.succ V.omegaTwo) G.carrier (fun i => (β i).v) d
    (fun _ _ => (β _).mem)
  have r (i) (hi : V.mem i (V.succ V.omegaTwo)) : seen G S i = β i :=
    (congrArg (Point.read G) (u _ hi)).trans (Point.read_v _)
  refine ⟨S,(r _ ((V.mem_succ _ _).mpr (.inl (zero_two V)))).trans h.1,
    (r _ (end_mem V)).trans h.2.1,?_⟩
  intro i hi
  rw [r _ hi]
  refine ⟨(h.2.2 i hi).1,fun e => ?_⟩
  obtain ⟨x,hx,t⟩ := (h.2.2 i hi).2 e
  refine ⟨_,hx,fun j hj n => ?_⟩
  dsimp only
  rw [r _ ((cut V).1 _ hi _ hj)]
  exact t j hj n

theorem unique {D : Point G → Prop} (a : Sum C α p') (b : Sum D α q') : p' = q' := by
  obtain ⟨S,u⟩ := a
  obtain ⟨T,w⟩ := b
  rw [←u.2.1,←w.2.1]
  apply IU16410.Construct.induct (fun i => seen G S i = seen G T i)
    (IU16410.DP.eqG (DG.read ((DF.const _ S).ev (DF.input V)))
      (DG.read ((DF.const _ T).ev (DF.input V)))) (cut V).1 _ _ (end_mem V)
  intro i hi ih
  by_cases e : i = V.empty
  · subst i; exact u.1.trans w.1.symm
  obtain ⟨j,k,p,q⟩ := witness (common (ord_mem (cut V) hi)
    ((u.2.2 i hi).2 e) ((w.2.2 i hi).2 e))
  rw [p,q,ih _ k]

end Balance
end Interval
end IU1636.Relative
