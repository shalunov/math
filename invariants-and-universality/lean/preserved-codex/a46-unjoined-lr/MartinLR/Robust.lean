import MartinLR.OrderSchedule
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Signed
open Classical Computes
open FirstJump.Coding.Internal (v vd vD vdD Clock pos limit_local agree_limit clock)
open FirstJump.Majorants.Internal
open FirstJump.Internal.Shifted (tables join_window)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open MartinLR.Distribution Hyp
universe u
variable {M : Model.{u}} {x y z r s t m P E : Real M} {a b d e i j n q g w k l p : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z : Γ → Real M} {I J K : Γ → N M}
variable {f : Fn M} {K₀ : Real M} {v₀ : Full K₀} {J₀ : Weighted.Catalog x}
variable {F : Real M → M.obj} {β Δ u : Real M → Real M}
set_option maxHeartbeats 3100000
set_option maxRecDepth 5100

/-- The whole output row, including dependence on the array, is robust
at a successful point. k is the grid depth and p is the precision. -/
def Deep (β Δ : Real M → Real M) (e n g l : N M) (y m s : Real M) :=
  Emits (β y) (Δ y) m e n g s ∧
  ∀ k p, l ≤ k →
    pow p ≤ S (L2.approx (tables Δ y) (cp (cp e n) g) k p (join m s))

def packed (y s : Real M) := join (seedPart y) s

theorem at_packed (a : Emits (β y) (Δ y) m e n g s) :
    reports β Δ (pairPart y) m e n (packed y s) = g := by
  apply read_order
  simp only [packed,Function.comp_apply,pair_join,seed_join,split_join]
  exact a

theorem robust (h : Data F v₀ E i u β Δ) (a : Emits (β y) (Δ y) m e n g s) :
    ∃ l, ∀ y' m' s', Agree y y' l → Agree m m' l → Agree s s' l →
      Deep β Δ e n g l y' m' s' := by
  obtain ⟨r,A⟩ := a.window (h.rows.valid.1 _)
  obtain ⟨r₀,L⟩ := h.rows.valid.2 y r
  have v₀' : Weighted.Ordering n (reports β Δ (pairPart y) m e n (packed y s)) :=
    (at_packed a).symm ▸ a.letter.1
  obtain ⟨w,G,T⟩ := h.fills v₀'
  simp only [packed,pair_join,seed_join,split_join] at T
  obtain ⟨j,o⟩ := FirstJump.Majorants.Internal.persistent (E:=E) (b:=β y)
    (h:=cp (cp e n) G) w
  obtain ⟨r₁,J⟩ := h.rows.valid.2 y j
  refine ⟨plus (plus r r₀) (plus w r₁),fun y' m' s' a₀ a₁ a₂ => ?_⟩
  have v := ll (leP r r₀) (leP (plus r r₀) (plus w r₁))
  have z := ll (leP w r₁) (leQ (plus r r₀) (plus w r₁))
  obtain ⟨d,c⟩ := L y' (a₀.mono (ll (leQ _ _) (leP _ _)))
  have B := A _ _ _ _ (h.rows.valid.1 _) d c (a₁.mono v) (a₂.mono v)
  refine ⟨B,fun k p b => ?_⟩
  obtain ⟨d',c'⟩ := J y' (a₀.mono (ll (leQ _ _) (leQ _ _)))
  have U : Filled E β Δ (pairPart y') m' e n w (packed y' s') := by
    refine ⟨G, fun t => ?_⟩
    simp only [packed,pair_join,seed_join,split_join]
    have eq : Agree (join (join m s) t) (join (join m' s') t) w :=
      join_window (join_window (a₁.mono z) (a₂.mono z)) (fun _ _ => rfl)
    obtain ⟨a,b,c,f⟩ := trialL _ _ _ _ _ _ _ eq (T t)
    exact ⟨a,b,o d' c' a b.1 c,f⟩
  have D := (h.hit U (ll z b) p).2
  rw [at_packed B] at D
  simpa only [packed,pair_join,seed_join,split_join] using D

end MartinLR.Signed
