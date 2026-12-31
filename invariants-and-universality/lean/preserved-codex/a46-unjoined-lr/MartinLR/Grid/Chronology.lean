import MartinLR.Grid.Clock
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 255000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Clock
open Computes
variable {p s r : N M} {X : Real M} {E : Entries M}

/-- Finite observations of chronological searches for tree S k.
    A tagged leaf must carry a reachable root. The earlier timing
    decisions are fixed before its tag can be released. -/
structure History (E : Entries M) (f : Fn M) (k r : N M) : Prop where
  ready : ∀ s p j, tagged (get f (S k) s p j) →
    let y := get f (S k) s p j
    p < s ∧ j < s ∧ depth y ≤ s ∧ root y+r ≤ depth y ∧
      ∃ X, E.Path (root y) k p X
  earlier : ∀ s p j, tagged (get f (S k) s p j) →
    ∀ t, s ≤ t → ∀ i, i ≤ j → get f (S k) t p i = get f (S k) s p i

theorem amount_in (u : Inside f) (k s p : N M) :
    Inside (fun i => amount s (get f k s p i)) := by
  have y := (FnV.fixed u).call ((Num.const k).cp ((Num.const s).cp
    ((Num.const p).cp (Num.norm (V.root M)))))
  exact graph_exists (Num.cond (y.lo.eq (Num.const _)) (powD ((Num.const _).cut y.hi.hi.lo))
    (Num.const _))

theorem printD {I J : Γ → N M} {o : Fn M} (u : Computes o f)
    (k s r : N M) (p : Num A I) (j : Num A J) :
    D A (fun z => Print f k s (I z) (J z) r) := by
  have q := (printPC u (kon k) (kon s) ident.left ident.right (kon r)).localPred (p.cp j)
  simp only [lo_cp,hi_cp] at q
  exact q

theorem prior_up (u : Inside f) (h : History E f k r)
    (a : tagged (get f (S k) s p j)) (b : N M) :
    prior f (S k) (s+b) p j = prior f (S k) s p j*pow b := by
  unfold prior
  rw [←sum_rmul (amount_in u _ _ _)]
  apply sigma_eq (amount_in u _ _ _) (fnProd (amount_in u _ _ _) (inside_const _))
  intro i hi
  rw [h.earlier _ _ _ a (s+b) (leP _ _) _ (le_of_lt hi)]
  unfold amount
  split
  next q => exact refine_units (h.ready _ _ _ q).2.2.1 _
  exact (times0 _).symm

theorem print_up (u : Inside f) (h : History E f k r)
    (a : Print f (S k) s p j r) (l : s ≤ t) :
    Print f (S k) t p j r := by
  obtain ⟨b,rfl⟩ := apart l
  have x := h.ready _ _ _ a.1
  have y := h.earlier _ _ _ a.1 _ (leP _ b) j (refl _)
  unfold Print
  rw [y]
  refine ⟨a.1,?_⟩
  rw [plus_eq,prior_up u h a.1,refine_units (ll (leP _ _) (ll x.2.2.2.1 x.2.2.1)),
    show ∀ a b c : N M, a*(b*c) = a*b*c from fun _ _ _ => by grind,
    show ∀ a b c : N M, a*(b*c) = a*b*c from fun _ _ _ => by grind]
  exact mul_rlt a.2 (pow_pos _)

def event (f : Fn M) (k s r p j : N M) (X : Real M) :=
  Print f k s p j r ∧ InCyl X (word (get f k s p j))

theorem eventD {I J : Γ → N M} {X : Γ → Real M} {o : Fn M} (u : Computes o f)
    (k s r : N M) (p : Num A I) (j : Num A J) (x : RV A X) :
    D A (fun z => event f k s r (I z) (J z) (X z)) :=
  (printD u k s r p j).and (inCylD x
    ((FnV.fixed u.1).call ((Num.const k).cp ((Num.const s).cp (p.cp j)))).hi.hi)

theorem size_event (h : History E f k r) (s p j : N M) :
    size (event f (S k) s r p j) s ≤ amount s (get f (S k) s p j) := by
  by_cases a : Print f (S k) s p j r
  · have e : event f (S k) s r p j = fun X => InCyl X (word (get f (S k) s p j)) :=
      funext fun _ => propext (and_iff_right a)
    rw [e,cylinder (h.ready _ _ _ a.1).2.2.1,amount,ite_eq_left a.1]
    exact refl _
  rw [empty_size (P:=event f (S k) s r p j) (fun _ b => a b.1)]
  exact zle _

theorem root_size (h : History E f k r) (a : tagged (get f (S k) s p j)) :
    units s (root (get f (S k) s p j)) ≤ size (E.Path s k p) s := by
  obtain ⟨_,_,v,b,X,q⟩ := h.ready _ _ _ a
  have z := ll (leP _ _) (ll b v)
  exact dropL (pow_pos _) (ll (.inl (units_eq z)) (Issue.support q z))
end Schedule.Clock

end MartinLR.Grid
