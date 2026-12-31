import MartinLR.Grid.Lookup
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 250000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Walk
open Computes RR.Internal.Cubical MartinLR.Hyp FirstJump.Minima.Internal
variable {o F G H I : Fn M} {U Z Y w K : Real M} {e : N M}

theorem effectsPC (v : Computes o g) (n : Computes o F) (a : Computes o G) (s : Computes o H) :
    Computes o (fun z => effects g (F z) (G z) (H z)) :=
  (Check.eq s (kon 0)).choose (kon 0) (fullPC v n a s)

theorem storePC (v : Computes o g) (c : Computes o F) (x : Computes o I)
    (n : Computes o G) (s : Computes o H) :
    Computes o (fun z => storeLeaf g (F z) (I z) (G z) (H z)) := by
  have a := x.right.right.right.right.left
  have t := concatPC x.right.right.left (effectsPC v n a s)
  have l := (c.pair (x.left.pair (n.pair s))).pair x.right.right.right.right.right
  exact x.left.succ.pair (x.right.left.pair (t.pair (n.pair (a.pair l))))

theorem leafPC (u : Computes o f) (v : Computes o g) : Computes o (leaf f g) := by
  have c := ident (o:=o) |>.left
  have x := ident (o:=o) |>.right
  have d := c.right.right.left
  have a := c.right.right.right.left
  have n := lengthPC x.right.right.right.left x.left c.right.left c.right.right.right.right
    (u.ap (d.pair a))
  exact storePC v c x n (u.ap (d.pair a.succ))

theorem log_entry (f g : Fn M) (c x : N M) :
    let y := leaf f g (cp c x)
    lo y = S (lo x) ∧ previous y = request f c x ∧ ledger y = ledger x ∧
      limit y = limit x ∧
      transcript y = cp (item c (lo x) (request f c x) (close f c)) (transcript x) := by
  simp only [leaf_at,previous,ledger,limit,transcript,storeLeaf,lo_cp,hi_cp]
  exact ⟨trivial,trivial,trivial,trivial,trivial⟩

theorem support_eq (f g : Fn M) (c x : N M) :
    support (leaf f g (cp c x)) =
      concat (support x) (effects g (request f c x) (limit x) (close f c)) := by
  simp only [leaf_at,storeLeaf,support,lo_cp,hi_cp]

theorem on_complete (h : Guarded U Z e f) (v : Computes o g)
    (p : addr c < rank Z (dep c)) (x r : N M) :
    recorded r (leaf f g (cp c x)) ↔ recorded r x ∨
      ∃ l, request f c x ≤ l ∧ l ≤ close f c ∧
        ∃ j, j ≤ request f c x ∧ j ≤ limit x ∧
          contains (g (cp (cp (request f c x) l) j)) r := by
  change contains (support (leaf f g (cp c x))) r ↔ _
  rw [support_eq,contains_concat,effects,ite_eq_right (first_pos (completed h p)),all_rows v]
  rfl

theorem on_terminal (h : Guarded U Z e f) (g : Fn M)
    (p : addr c = rank Z (dep c)) (x r : N M) :
    recorded r (leaf f g (cp c x)) ↔ recorded r x := by
  change contains (support (leaf f g (cp c x))) r ↔ _
  rw [support_eq,contains_concat,effects,ite_eq_left (terminal h p)]
  exact ⟨fun b => b.resolve_right (contains_empty _),Or.inl⟩

/-- Uniform evaluation of the deterministic root from the fixed
    order code, the minimum and the full description support lists.
    The event contents are unnecessary during this traversal. -/
theorem reports (h : Full K) (a : TLe K w) (c : TLe (Cut.table K) w)
    (b : TLe w Y) (u : TLe U Y) (z : TLe Z Y) (m : RandomMinimum U Z)
    (v : Computes (IU823FO.bit Y) g) :
    ∃ e, (∀ d i, (∃ s, First U e d i s) ↔ i ≤ rank Z d) ∧
    ∃ f d : Fn M, Computes (IU823FO.bit Y) f ∧ Guarded U Z e f ∧
      Computes (IU823FO.bit w) d ∧ (machine K Z d (leaf f g)).Correct K ∧
    ∃ F : Fn M, Computes (IU823FO.bit Y) F ∧ ∀ n x,
      (machine K Z d (leaf f g)).Reaches (visit n x 0) (done (F (cp n x)) 0) := by
  obtain ⟨e,t⟩ := guarded_minimum m
  obtain ⟨f,q,r⟩ := lookup u z t
  obtain ⟨d,w',o,l⟩ := evaluator h a c b z (leafPC q v)
  exact ⟨e,t,f,d,q,r,w',o,l⟩
end Schedule.Walk

end MartinLR.Grid
