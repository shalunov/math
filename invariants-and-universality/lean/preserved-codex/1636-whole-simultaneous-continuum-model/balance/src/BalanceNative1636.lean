import BalancePresent1636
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

namespace Guest
variable {s : Letters G} (u' : Guest s K E A X Y f I μ)

abbrev actual {s : Letters G} (g : Guest s K E A X Y f I μ)
    {k : V.obj} (l : V.mem k K) (x y : Point G) : Point G :=
  ⟨μ k x.v y.v,g.part.sig.closed _ l x.mem y.mem⟩

theorem Lifts.apply {g : Guest s K E A X Y f I μ} (p : g.Lifts x α) (q : g.Lifts y β)
    (l : V.mem k K) : g.Lifts (law V f I μ k x y) (fun i => g.actual l (α i) (β i)) :=
  p.op q l (w:=g.actual l) (fun _ _ => rfl)

theorem Lifts.by_value {g : Guest s K E A X Y f I μ} (p : g.Lifts x α) (q : g.Lifts y β)
    (h : ∀ i, (α i).v = (β i).v) : x = y := p.eq q fun i => Point.ext (h i)

theorem linear (g : Guest s L E S X Y f I μ) (h : Field V.toSets K A B z e)
    (a : Alphabet V.toSets K L) (w : Derivation.Linear V.toSets K A B e G.carrier μ) :
    Derivation.Linear V.toSets K A B e Y (law V f I μ) := by
  have scalar {k} (m : V.mem k K) : V.mem (V.ordered V.empty k) L :=
    (a _).mpr (.inr (.inr (.inr ⟨k,m,rfl⟩)))
  have add : V.mem V.one L := (a _).mpr (.inr (.inl rfl))
  have mul := symbol_mul a
  refine ⟨?_,?_,?_,?_⟩
  · intro l x y m r t
    obtain ⟨u,p⟩ := g.lift r
    obtain ⟨v,q⟩ := g.lift t
    exact (p.apply q (scalar m)).by_value (p.apply p (scalar m))
      fun i => w.1 _ _ _ m (u i).mem (v i).mem
  · intro x r
    obtain ⟨u,p⟩ := g.lift r
    exact (p.apply p (scalar h.2.2.2.1)).by_value p fun i => w.2.1 _ (u i).mem
  · intro b c x j k r
    obtain ⟨u,p⟩ := g.lift r
    have v := p.apply p (scalar j)
    have t := p.apply p (scalar k)
    exact ⟨(p.apply p (scalar (field_closed h.2.1 j k))).by_value (t.apply t (scalar j))
      (fun i => (w.2.2.1 _ _ _ j k (u i).mem).1),
      (p.apply p (scalar (field_closed h.1 j k))).by_value (v.apply t add)
        (fun i => (w.2.2.1 _ _ _ j k (u i).mem).2)⟩
  intro l x y m r t
  obtain ⟨u,p⟩ := g.lift r
  obtain ⟨v,q⟩ := g.lift t
  have j := p.apply p (scalar m)
  have k := q.apply q (scalar m)
  have d := p.apply q add
  have b := p.apply q mul
  exact ⟨(d.apply d (scalar m)).by_value (j.apply k add) (fun i => (w.2.2.2 _ _ _ m (u i).mem (v i).mem).1),
    (j.apply q mul).by_value (b.apply b (scalar m)) (fun i => (w.2.2.2 _ _ _ m (u i).mem (v i).mem).2.1),
    (p.apply k mul).by_value (b.apply b (scalar m)) (fun i => (w.2.2.2 _ _ _ m (u i).mem (v i).mem).2.2)⟩

end Guest
end Balance
end Interval
end IU1636.Relative
