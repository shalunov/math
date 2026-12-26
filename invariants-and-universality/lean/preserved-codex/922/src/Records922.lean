import Candidates922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

namespace Numerical

open JPCube.Effective (Ar Fn RealVar)
open Computable
namespace Stage
variable {R : Ranking req} (D : Ranking (solves R))

def pick (a : ℕ) := solves R a ∧ ¬∃ b, D.before b a ∧ task b = task a ∧ agrees R (task a) a b

def matchesAt (a b j : ℕ) :=
  (pick D a ∧ pick D b) ∧ task b = j ∧ agrees R j a b ∧ prev a j = current b

def record (a : ℕ) := pick D a ∧ ∀ j, R.before j (task a) → ∃ b, matchesAt D a b j

theorem high_pick : High (pick D) := by
  let d := fun z : ℕ × ℕ => solves R z.1 ∧ D.before z.2 z.1
  obtain ⟨p,hp,e⟩ := (agree_two R (ct.comp fst) fst snd (d := d)
    (fun _ h => ⟨h.1.1.1,h.1.1,(D.prior h.1 h.2).1⟩)).pos
  have g : Low (fun a => ∃ b, D.before b a ∧ task b = task a ∧ p (a,b)) := by
    apply Low.ex
    apply (D.low.sub (snd.pair fst)).and
    exact (Low.atom (Primrec.eq.comp (pl.comp Primrec.snd) (pl.comp Primrec.fst)).computablePred).and hp
  exact ((high_solves R).and g.neg).iff fun a => and_congr_right fun ha =>
    not_congr (exists_congr fun b => and_congr_right fun hb =>
      and_congr Iff.rfl (e (a,b) ⟨ha,hb⟩))

theorem high_matches : High (fun u : (ℕ × ℕ) × ℕ => matchesAt D u.1.1 u.2 u.1.2) := by
  let d := fun u : (ℕ × ℕ) × ℕ => pick D u.1.1 ∧ pick D u.2
  have f : High d := ((high_pick D).sub (fst.comp fst)).and ((high_pick D).sub snd)
  let e := fun u : (ℕ × ℕ) × ℕ => d u ∧ task u.2 = u.1.2
  have he : High e := f.and (High.atom (Primrec.eq.comp (pl.comp Primrec.snd)
    (Primrec.snd.comp Primrec.fst)).computablePred)
  have g := (agree_two R (snd.comp fst) (fst.comp fst) snd (d := e)
    (fun u h => ⟨h.2 ▸ h.1.2.1.1.1,h.1.1.1.1,h.1.2.1.1⟩)).and
    (match_two (snd.comp fst) (fst.comp fst) snd (fun _ h => ⟨h.1.1.1.1,h.1.2.1.1⟩))
  exact (g.neg.high he).iff fun _ => and_assoc

theorem high_record : High (record D) := by
  apply (high_pick D).and
  apply High.all
  apply High.imp
  · exact R.low.sub (snd.pair (ct.comp fst))
  apply High.ex
  exact high_matches D

theorem minimal {P : ℕ → Prop} {S : Ranking P} (F : ℕ → Prop)
    (g : ∀ a, F a → P a) (h : ∃ a, F a) : ∃ a, F a ∧ ∀ b, S.before b a → ¬F b := by
  obtain ⟨a,ha⟩ := h
  have ac := S.acc (g a ha)
  clear g
  induction ac with
  | intro a _ ih =>
    by_cases e : ∃ b, S.before b a ∧ F b
    · obtain ⟨b,p,q⟩ := e
      exact ih b p q
    exact ⟨a,ha,fun b p q => e ⟨b,p,q⟩⟩

theorem pick_unique {a b : ℕ} (ha : pick D a) (hb : pick D b) (e : task a = task b)
    (g : agrees R (task a) a b) : a = b := by
  rcases D.total ha.1 hb.1 with h|h|h
  · exact (hb.2 ⟨a,h,e,fun j hj => (g _ (e.symm ▸ hj)).symm⟩).elim
  · exact h
  exact (ha.2 ⟨b,h,e.symm,g⟩).elim

theorem pick_exists {i : ℕ} {L : ℕ → Q}
    (f : ∃ a, solves R a ∧ task a = i ∧ ∀ j, R.before j i → prev a j = L j) :
    ∃ a, pick D a ∧ task a = i ∧ ∀ j, R.before j i → prev a j = L j := by
  obtain ⟨a,⟨ha,rfl,g⟩,m⟩ := minimal (S := D) _ (fun _ h => h.1) f
  refine ⟨a,⟨ha,?_⟩,rfl,g⟩
  rintro ⟨b,h,e,u⟩
  exact m b h ⟨D.prior ha h,e,fun j hj => (u j hj).symm.trans (g j hj)⟩

theorem restrict_record {a b j : ℕ} (ha : record D a) (hj : R.before j (task a)) (m : matchesAt D a b j) :
    record D b := by
  obtain ⟨⟨_,hb⟩,rfl,h,_⟩ := m
  refine ⟨hb,fun k hk => ?_⟩
  obtain ⟨c,⟨_,hc⟩,e,g,v⟩ := ha.2 k (R.trans hk hj)
  exact ⟨c,⟨hb,hc⟩,e,fun l hl => (h l (R.trans hl hk)).symm.trans (g l hl),
    (h k hk).symm.trans v⟩

theorem record_unique {i : ℕ} (hi : req i) : ∀ a b, record D a → record D b →
    task a = i → task b = i → a = b := by
  induction R.acc hi with
  | intro i _ ih =>
    intro a b ha hb ea eb
    apply pick_unique D ha.1 hb.1 (ea.trans eb.symm)
    rw [ea]
    intro j hj
    obtain ⟨p,hp⟩ := ha.2 j (ea.symm ▸ hj)
    obtain ⟨q,hq⟩ := hb.2 j (eb.symm ▸ hj)
    have e := ih j hj (R.prior hi hj) p q (restrict_record D ha (ea.symm ▸ hj) hp)
      (restrict_record D hb (eb.symm ▸ hj) hq) hp.2.1 hq.2.1
    exact hp.2.2.2.trans ((congrArg current e).trans hq.2.2.2.symm)

end Stage
end Numerical
end IU922
