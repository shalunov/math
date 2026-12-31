import MartinLR.OrderProcess
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR
open Classical Computes RR.Internal.Chart RR.Internal.Consumer
open FirstJump.Internal.Shifted (Regular present presentVarD Decided decidedD regular_decides
  Refines stable_decisions join_window)
universe u
variable {M : Model.{u}} {b B m r s t v x y : Real M} {d e g i j n q w : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z U : Γ → Real M} {I J K : Γ → N M}
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000
open Weighted RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
open RR.Internal.Listing.Lottery.Shift
open FirstJump.Minima.Internal (evenPart oddPart even_join odd_join)
variable {F : Real M → M.obj} {f P Z₀ : Real M} {β Δ : Real M → Real M} {J₀ : Catalog x}
open FirstJump.Majorants.Internal (pairPart seedPart pairD seedD pair_join seed_join
  pair_agree seed_agree split_join)

open FirstJump.Internal.Shifted (regularVarD)
open RR.Internal.Reading (from_closed)

/-- A lower program and an input-based cost bound are fixed by the
index i. Neither a stream nor an order table is selected globally. -/
def IndexedRun (β Δ : Real M → Real M) (x f m : Real M) (j i : N M) (r : Real M) :=
  Regular (Δ (pairPart r)) (seedPart r) ∧
    ∃ (y : Real M) (a : M.obj),
      Finite.Implements (join f r) (lo i) (Cyl y) ∧
      MartinLof (jump (join x r)) y ∧
      Finite.Implements (join (present (β (pairPart r)) (Δ (pairPart r)) (seedPart r)) m)
        j (val M a) ∧
      (∀ n, Weighted.Ordering n (val M a n)) ∧
      Summable (universal (join x r)) y (val M a) (hi i)

theorem indexedD (a : Field (fun r => (β r).v)) (c : Field (fun r => (Δ r).v))
    (x f m : Real M) (j : N M) : ChoiceDef M (IndexedRun β Δ x f m j) := by
  intro Γ C I X i r
  have b : RV C (fun z => β (pairPart (X z))) := a.graph (pairD r)
  have B : RV C (fun z => Δ (pairPart (X z))) := c.graph (pairD r)
  apply D.and (regularVarD B (seedD r))
  apply D.exR; apply D.ex
  let y := (RV.view (V.last C)).up
  let g : FnV C.up.up (fun z => val M z.2) :=
    Num.val (V.last C.up).up (Num.norm (V.last _))
  let n := Num.norm (V.last C.up.up)
  have w : FnV C.up.up (fun z => Cyl (view M z.1.2)) := cylD y.up n
  have l := (RV.const x).join r
  have u := (presentVarD b B (seedD r)).join (RV.const m)
  apply D.and (runD ((RV.const f).join r.up.up) i.lo.up.up w)
  apply D.and (mlD (jumpD l.up.up) y)
  apply D.and (runD u.up.up (Num.const j) g)
  apply D.and
  · apply D.allN
    exact Weighted.orderingD n (g.up.call n)
  exact Weighted.summableD l.up.up y g i.hi.up.up

theorem RankRow.indexed (h : RankRow (β (pairPart r)) (Δ (pairPart r)) m t v i (seedPart r))
    (l : TLe (join x r)
      (join (present (β (pairPart r)) (Δ (pairPart r)) t) (seedPart r)))
    (u : TLe (join v (seedPart r)) (join f r)) :
    ∃ a, IndexedRun β Δ x f m (lo (hi i)) a r := by
  obtain ⟨p,y,z,q⟩ := h
  have h₁ := (RankRow.read q).1.trans u
  have h₂ : Computes (bit (join f r)) (Cyl y) :=
    Computes.tab (r:=fun _ => bit y) ident (Computes.ap h₁ ident.right)
  obtain ⟨e,k⟩ := Finite.compile h₂
  obtain ⟨d,w⟩ := Weighted.monotone l (RankRow.read q).2.1 ⟨_,q.2.2.2.2⟩
  refine ⟨cp e d,p,y,z,?_,random_down (jump_mono l) q.2.1,q.2.2.1,q.2.2.2.1,?_⟩
  · rw [lo_cp]; exact k
  rw [hi_cp]; exact w

theorem fixed_closed {P : N M → Real M → Prop} (ad : AD M) (p : ChoiceDef M P)
    (h : RR.Internal.Positive (fun r => ∃ i, P i r)) :
    ∃ i U l, ¬Thin (fun r => ¬OpenAt U 0 r) l ∧ ∀ r, ¬OpenAt U 0 r → P i r := by
  obtain ⟨k,t⟩ := h
  have v : ∃ i, ¬Thin (P i) (plus k (S i)) := by
    apply Classical.byContradiction
    exact fun u => t (thin_sum ad p fun i => not_not.mp fun y => u ⟨i,y⟩)
  obtain ⟨i,j⟩ := v
  apply Classical.byContradiction
  intro u
  apply j
  apply from_closed ad (fun x => p (Num.const i) x)
  intro U a
  exact not_not.mp fun z => u ⟨i,U,_,z,a⟩

end MartinLR
