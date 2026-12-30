import FirstJump.Internal.Estimates.Limit
import RR.ModelExhaust

/-! Selectors are three internal integers. The word table indexes the
model's cylinder codes directly. A return outside Level k is blank. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open RR.Internal.Listing.Lottery.Shift

structure Selector (M : Model.{u}) where
  k : N M
  l : N M
  table : N M

def NullSet (P : Real M → Prop) := ∀ b : N M, Thin P b

theorem cylinder_region (a : Real M) (m : N M) :
    Region M (fun x => Cyl x m = Cyl a m) :=
  fun x => (cylD x (Num.const _)).eq (Num.const _)

theorem cylinder_size (a : Real M) (m : N M) :
    size (fun x => Cyl x m = Cyl a m) m = 1 := by
  have h : Card (slice (fun x => Cyl x m = Cyl a m) m) 1 :=
    Card.one (a:=Cyl a m) fun w => ⟨fun ⟨_,e,r⟩ => e.trans r,fun e => ⟨a,e,rfl⟩⟩
  exact h.value

theorem clopen_nonnull {P : Real M → Prop} {n : N M} (u : Region M P)
    (v : Local n P) (h : NullSet P) (x : Real M) : ¬ P x := by
  intro e
  have p : 1 ≤ size P n := by
    rw [← cylinder_size x n]
    apply size_mono (cylinder_region x n) u
    intro y r
    exact v x y (agreeCyl (by rw [← r]; exact IU821FO.own _ _)) e
  have t := ll (stretch_mono (S n) p) (clopen_price u v (h (S n)))
  rw [stretch_s] at t
  exact nlt t (by simpa only [p0,pow] using strictR (pow n) (pow_pos n))

namespace Selector
variable {q : Selector M} {Z : Real M → Real M} {r u : Real M}

def read (q : Selector M) (r : Real M) := look q.table (Cyl r q.l)
def Hit (q : Selector M) (r u : Real M) := q.read r = Cyl u q.k
def Miss (q : Selector M) (Z : Real M → Real M) (r : Real M) :=
  Level q.k (q.read r) ∧ q.read r ≠ Cyl (Z r) q.k
def Matches (q : Selector M) (Z : Real M → Real M) := NullSet (q.Miss Z)

theorem hitD (q : Selector M) {x y : Γ → Real M} (a : RV A x) (b : RV A y) :
    D A (fun z => q.Hit (x z) (y z)) :=
  ((Num.const _).look (cylD a (Num.const _))).eq (cylD b (Num.const _))

theorem respects {s : Real M} (e : Agree r s q.l) : q.read r = q.read s :=
  congrArg (look q.table) (cyl_eq e)

theorem blank (h : ¬Level q.k (q.read r)) (u : Real M) : ¬ q.Hit r u :=
  fun e => h ⟨u,e⟩

theorem full (h : Level q.k (q.read r)) :
    size (q.Hit r) q.k = 1 := by
  obtain ⟨a,e⟩ := h
  have t : q.Hit r = fun x => Cyl x q.k = Cyl a q.k := by
    funext x
    exact propext (by unfold Hit;rw [e,eq_comm])
  rw [t,cylinder_size]

/-- Every internal function on the finite prefix codes can be used as
a table. The bound is the model's finite bound, including nonstandard l. -/
theorem tabulate (k l : N M) {f : Fn M} (h : Inside f) :
    ∃ t, ∀ r, (Selector.mk k l t).read r = f (Cyl r l) := by
  obtain ⟨n,e⟩ := (level_count l).bounded
  exact ⟨tab n f,fun r => look_tab h (e _ ⟨r,rfl⟩)⟩

theorem Matches.restrict (h : q.Matches Z) (u : Real M) :
    NullSet (fun r => q.Hit r u ∧ Cyl (Z r) q.k ≠ Cyl u q.k) :=
  fun b => (h b).sub (fun _ p => ⟨⟨u,p.1⟩,fun e => p.2 (e.symm.trans p.1)⟩)

/-- On a certified cell where the second transformed prefix is fixed,
an a.e. match is exact. This never evaluates the match at an isolated
discontinuity of the scalar transform. -/
theorem Matches.cell (h : q.Matches Z) {m : N M} (l : q.l ≤ m)
    (stable : ∀ s, Agree r s m → Cyl (Z r) q.k = Cyl (Z s) q.k)
    (g : q.Hit r u) : Cyl (Z r) q.k = Cyl u q.k := by
  apply Classical.byContradiction
  intro e
  have a : NullSet (fun s => Cyl s m = Cyl r m) := by
    intro b
    refine (h b).sub ?_
    intro s p
    have t : Agree r s m := agreeCyl (by rw [← p];exact IU821FO.own _ _)
    have v : q.read s = Cyl u q.k := (respects (t.mono l)).symm.trans g
    exact ⟨⟨u,v⟩,fun y => e ((stable s t).trans (y.symm.trans v))⟩
  exact clopen_nonnull (cylinder_region r m)
    (fun _ _ d v => (cyl_eq d).symm.trans v) a r rfl

end Selector
end FirstJump.Internal.Estimates
