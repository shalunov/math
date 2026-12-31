import MartinLR.Grid.Root
import FirstJump.Minima.Internal.Approximation
import FirstJump.Transfer.Internal.Limits
import RR.ModelTickets
import RR.ModelPairSplit
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule
open Computes IU8114.Finite RR.Internal.Cubical FirstJump.Minima.Internal
variable {X Y T T' Z : Real M} {s r e : N M}

/-- At stage s the finite evaluator admits only tables below s.
    The tested scalar threshold is a/2^d. -/
def Cross (X : Real M) (e d a s : N M) :=
  ∃ t, t < s ∧ Verified X t ∧ ∃ i, i < s ∧ ∃ y, y < s ∧
    Row t e i y ∧ stretch a i < stretch y d

theorem crossD {E H K J : Γ → N M} (X : Real M)
    (e : Num A E) (d : Num A H) (a : Num A K) (s : Num A J) :
    D A (fun z => Cross X (E z) (H z) (K z) (J z)) := by
  let t := Num.norm (V.last A)
  let i := Num.norm (V.last A.up)
  let y := Num.norm (V.last A.up.up)
  refine D.exN ((t.lt s.up).and ((verifiedD X t).and (D.exN ((i.lt s.up.up).and
    (D.exN ((y.lt s.up.up.up).and ?_))))))
  exact (Finite.rowD t.up.up e.up.up.up i.up y).and
    ((stretchD a.up.up.up i.up).lt (stretchD y d.up.up.up))

theorem crossPC {a b c d : Fn M} (X : Real M)
    (e : Computes (IU823FO.bit X) a) (p : Computes (IU823FO.bit X) b)
    (q : Computes (IU823FO.bit X) c) (s : Computes (IU823FO.bit X) d) :
    Check (IU823FO.bit X) (fun z => Cross X (a z) (b z) (c z) (d z)) := by
  unfold Cross
  apply checkSome _ s
  apply Check.both (verifiedPC X ident.right)
  apply checkSome _ (s.ap ident.left)
  apply checkSome _ (s.ap ident.left.left)
  exact (rowPC ident.left.left.right (e.ap ident.left.left.left) ident.left.right ident.right).both
    (Check.lt (shiftPC (q.ap ident.left.left.left) ident.left.right)
      (shiftPC ident.right (p.ap ident.left.left.left)))

theorem cross_mono (h : Cross X e d a s) (v : s ≤ r) : Cross X e d a r := by
  obtain ⟨t,l,g,i,b,y,c,u,z⟩ := h
  exact ⟨t,tll l v,g,i,tll b v,y,tll c v,u,z⟩

theorem cross_local (h : Agree X Y s) : Cross X e d a s ↔ Cross Y e d a s := by
  have w (t : N M) (u : t < s) := Joint.verified_local (t:=t) (h.mono (ll (lo_le _) (le_of_lt u)))
  constructor
  · rintro ⟨t,l,g,v⟩
    exact ⟨t,l,(w t l).mp g,v⟩
  rintro ⟨t,l,g,v⟩
  exact ⟨t,l,(w t l).mpr g,v⟩

theorem tape_cross (h : Agree T T' n) (u : s ≤ n) (w : Real M) :
    Cross (join w T) e d a s ↔ Cross (join w T') e d a s :=
  cross_local ((join_agree (x:=w) (y:=w) (fun _ _ => rfl) h).mono (ll u (leP _ _)))

def First (X : Real M) (e d a s : N M) := Machine.Smallest (Cross X e d a) s

theorem first_local (h : Agree T T' n) (u : s ≤ n) (w : Real M) :
    First (join w T) e d a s ↔ First (join w T') e d a s :=
  and_congr (tape_cross h u w) (forall_congr' (fun _ => forall_congr' (fun l =>
    not_congr (tape_cross h (ll (le_of_lt l) u) w))))

theorem firstPC {a b c d : Fn M} (X : Real M)
    (e : Computes (IU823FO.bit X) a) (p : Computes (IU823FO.bit X) b)
    (q : Computes (IU823FO.bit X) c) (s : Computes (IU823FO.bit X) d) :
    Check (IU823FO.bit X) (fun z => First X (a z) (b z) (c z) (d z)) :=
  (crossPC X e p q s).both
    (checkEvery (T:=fun i j => ¬Cross X (a i) (b i) (c i) j)
      (crossPC X (e.ap ident.left) (p.ap ident.left) (q.ap ident.left) ident.right).neg s)

theorem first_exists (h : ∃ s, Cross X e d a s) : ∃ s, First X e d a s :=
  Machine.least (P:=Cross X e d a) (crossD X (Num.const _) (Num.const _)
    (Num.const _) (Num.norm (V.root M))) h

theorem before_first (h : First X e d a s) :
    ¬Cross X e d a r ↔ r < s :=
  ⟨fun g => (split_lt _ _).resolve_right (fun v => g (cross_mono h.1 v)),h.2 _⟩

/-- The crossing search inspects a compilation of the lower approximation.
    No assumption about a computation's use before the search is made. -/
theorem crossing_iff (g : Implements X e f) :
    (∃ s, Cross X e d a s) ↔ (∃ i, stretch a i < stretch (f i) d) := by
  constructor
  · rintro ⟨_,t,_,v,i,_,y,_,p,h⟩
    exact ⟨i,by rwa [g.read v p]⟩
  rintro ⟨i,h⟩
  obtain ⟨t,v,u⟩ := g.gives i
  have z := ll (lo_le t) (le_of_lt (next t))
  exact ⟨S t,t,next t,v,i,tll (range_row u).2.1 z,f i,tll (range_row u).2.2 z,u,h⟩

theorem rank_cross (h : MartinLof Y Z) (d a : N M) :
    (∃ s, stretch a s < stretch (rank Z s) d) ↔ a ≤ rank Z d := by
  constructor
  · rintro ⟨s,g⟩
    exact (total _ _).resolve_right fun v => by
      have b := rank_grow Z v s
      rw [comm d s] at b
      exact nlt (ll (rankLower Z s d) (le_of_lt b)) g
  intro v
  obtain ⟨s,l⟩ := strict_prefix h d
  refine ⟨plus d s,?_⟩
  rw [comm d s,stretch_assoc,comm s d]
  exact stretch_lt _ (llt (stretch_mono _ v) l)

theorem guarded_minimum (g : RandomMinimum X Z) :
    ∃ e, ∀ d a, (∃ s, First X e d a s) ↔ a ≤ rank Z d := by
  obtain ⟨f,u,_,_,v⟩ := g.leftCE
  obtain ⟨e,r⟩ := Finite.compile u
  refine ⟨e,fun d a => ?_⟩
  rw [←rank_cross g.1,←v.cut_iff,←crossing_iff r]
  exact ⟨fun ⟨s,h⟩ => ⟨s,h.1⟩,first_exists⟩
end Schedule

end MartinLR.Grid
