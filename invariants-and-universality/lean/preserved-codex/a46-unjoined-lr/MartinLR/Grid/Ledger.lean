import MartinLR.Grid.Terminate
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Walk
open Computes MartinLR.Hyp
variable {K : Real M} {o B P F G I : Fn M} {β ρ : N M}

def support (x : N M) := lo (hi (hi x))
def saved (r x : N M) := ∃ j, j < lo (ledger x) ∧ look (ledger x) j = r
def recorded (r x : N M) := ∃ j, j < lo (support x) ∧ look (support x) j = r

def select (K : Real M) (β r : N M) := if Cut.below K β r then r else 0
def entry (K : Real M) (β ρ l s i : N M) :=
  if i < lo l then look l i else
    if i = lo l then ρ else select K β (look s (cut i (S (lo l))))

def update (K : Real M) (β ρ l s : N M) :=
  tab (S (lo l)+lo s) (entry K β ρ l s)

def reserve (K : Real M) (β ρ x : N M) :=
  cp (lo x) (cp (update K β ρ (ledger x) (support x)) (hi (hi x)))

def reserveOp (K : Real M) (i : N M) := reserve K (lo i) (lo (hi i)) (hi (hi i))

theorem reserve_at (K : Real M) (b ρ x : N M) :
    reserveOp K (resume b ρ x) = reserve K (cutOf (lo b)) ρ x := by
  simp only [reserveOp,resume,lo_cp,hi_cp]

theorem selectPC (u : Computes o (IU823FO.bit K)) (b : Computes o B) (r : Computes o I) :
    Computes o (fun i => select K (B i) (I i)) := by
  have t := Check.eq (u.ap (r.succ.pair b.prev)) (kon 1)
  have d : Check o (fun i => Cut.below K (B i) (I i)) := by
    have a := ((Check.eq b (kon 0)).neg.both t.neg).neg
    unfold Check at *
    refine a.cong (fun i => ?_)
    apply congrArg (codeOf M)
    apply propext
    simp only [not_and,not_not,Cut.below,Hyp.Lt]
    exact or_iff_not_imp_left.symm
  exact d.choose r (kon _)

theorem entryPC (u : Computes o (IU823FO.bit K)) (b : Computes o B) (p : Computes o P)
    (f : Computes o F) (g : Computes o G) (i : Computes o I) :
    Computes o (fun z => entry K (B z) (P z) (F z) (G z) (I z)) :=
  i.iflt f.left (f.look i) ((Check.eq i f.left).choose p
    (selectPC u b (g.look (i.cut f.left.succ))))

theorem updatePC (u : Computes o (IU823FO.bit K)) (b : Computes o B) (p : Computes o P)
    (f : Computes o F) (g : Computes o G) :
    Computes o (fun z => update K (B z) (P z) (F z) (G z)) :=
  Computes.tab (r:=fun z => entry K (B z) (P z) (F z) (G z)) (f.left.succ.add g.left)
    (entryPC u (b.ap ident.left) (p.ap ident.left) (f.ap ident.left) (g.ap ident.left) ident.right)

theorem reservePC (u : Computes o (IU823FO.bit K)) : Computes o (reserveOp K) := by
  have x := ident (o:=o) |>.right.right
  exact x.left.pair ((updatePC u ident.left ident.right.left x.right.left x.right.right.left).pair
    x.right.right)

theorem entryIn (K : Real M) (β ρ l s : N M) : Inside (entry K β ρ l s) :=
  (entryPC (Computes.self (bitIn K)) (kon _) (kon _) (kon _) (kon _) ident).1

theorem saved_iff (K : Real M) (β ρ x r : N M) :
    saved r (reserve K β ρ x) ↔ saved r x ∨ r = ρ ∨
      (∃ i, i < lo (support x) ∧ select K β (look (support x) i) = r) := by
  simp only [saved,reserve,ledger,lo_cp,hi_cp,update,lo_tab]
  let l := lo (hi x)
  let s := support x
  constructor
  · rintro ⟨i,t,q⟩
    rw [look_tab (entryIn K β ρ l s) t] at q
    unfold entry at q
    split at q
    next h => exact .inl ⟨i,h,q⟩
    next h =>
      split at q
      next _ => exact .inr (.inl q.symm)
      next e =>
        have v := Sle.mpr (show lo l < i by
          rcases total i (lo l) with (w|w)|w
          · exact False.elim (e w)
          · exact False.elim (h w)
          exact w)
        obtain ⟨d,rfl⟩ := apart v
        rw [cut_plus] at q
        have g : d < lo s := (split_lt _ _).resolve_right fun a => nlt (monoR _ a) t
        exact .inr (.inr ⟨d,g,q⟩)
  rintro (⟨i,h,q⟩|rfl|⟨i,h,q⟩)
  · have t : i < S (lo l)+lo s := tll h (ll (le_of_lt (next _)) (leP _ _))
    refine ⟨i,t,?_⟩
    rw [look_tab (entryIn K β ρ l s) t,entry,ite_eq_left h,q]
  · have t : lo l < S (lo l)+lo s := tll (next _) (leP _ _)
    refine ⟨_,t,?_⟩
    rw [look_tab (entryIn K β _ l s) t,entry,ite_eq_right (ir _),ite_eq_left rfl]
  have t : plus (S (lo l)) i < S (lo l)+lo s := strictR _ h
  have y : lo l < plus (S (lo l)) i := tll (next _) (leP _ _)
  refine ⟨_,t,?_⟩
  rw [look_tab (entryIn K β ρ l s) t,entry,ite_eq_right (nlt (le_of_lt y)),
    ite_eq_right (Ne.symm (ne_of_lt y)),cut_plus]
  exact q

theorem progress (K : Real M) (β ρ x : N M) :
    saved ρ (reserve K β ρ x) ∧
    (∀ r, saved r x → saved r (reserve K β ρ x)) ∧
      ∀ r, recorded r x → Cut.below K β r → saved r (reserve K β ρ x) := by
  refine ⟨(saved_iff _ _ _ _ _).mpr (.inr (.inl rfl)),
    fun r t => (saved_iff _ _ _ _ _).mpr (.inl t),?_⟩
  rintro r ⟨i,h,q⟩ b
  exact (saved_iff _ _ _ _ _).mpr (.inr (.inr ⟨_,h,by rw [select,q,ite_eq_left b]⟩))
end Schedule.Walk

end MartinLR.Grid
