import MartinLR.Grid.Chronology
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 240000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Clock
open Computes
variable {p s r : N M} {X Y : Real M} {E : Entries M} {o : Fn M}

def batch (E : Entries M) (u : Computes o f) (k s r : N M) : Batch M where
  roots := s
  width := s
  P := E.Path s k
  J := event f (S k) s r
  rp := E.pathD _ _
  leaf := fun p _ _ _ _ _ j x => eventD u _ _ _ (Num.const p) j x
  family := by
    intro Γ A I X i x
    let j := Num.norm (V.last A)
    apply D.exN
    exact (j.lt (Num.const _)).and (eventD u _ _ _ i.up j x.up)

theorem valid (u : Computes o f) (h : History E f k r) (s : N M) :
    (batch E u k s r).Valid (pow r) s := by
  refine ⟨fun i _ => E.pathLocal _ _ i,?_,?_,?_⟩
  · intro i j q _ _ a b
    exact ne_of_lt q (E.unique a b)
  · intro p _ j _
    by_cases a : tagged (get f (S k) s p j)
    · obtain ⟨_,_,v,b,_⟩ := h.ready _ _ _ a
      refine ll (mul_lle _ (size_event h s p j)) ?_
      rw [amount,ite_eq_left a]
      exact ll (fraction b v) (root_size h a)
    refine ll (mul_lle _ (size_event h s p j)) ?_
    rw [amount,ite_eq_right a,←mul_eq,times_zero]
    exact zle _
  rintro p _ j _ ⟨_,a,_⟩
  have d : ChoiceDef M (event f (S k) s r p) := fun j x => eventD u _ _ _ (Num.const p) j x
  have c := sigma_mono (n:=j) (sizes_in d s) (amount_in u.1 (S k) s p)
    (fun i _ => size_event h _ _ i)
  exact llt (mul_lle _ c) (tll a.2 (mul_lle _ (root_size h a.1)))

theorem covers (u : Computes o f) (h : History E f k (g k)) (l : b ≤ s) :
    (batch E u k s (g k)).Covers (emit f g) (S k) b := by
  rintro y ⟨i,t,x,e,z⟩
  let v := lo i
  let p := lo (hi i)
  let j := hi (hi i)
  have r : i = cp v (cp p j) := by
    dsimp [v,p,j]
    rw [full_pair,full_pair]
  have q : v ≤ s := ll (lo_le _) (ll (le_of_lt t) l)
  rw [r,printed,pred_s] at e
  split at e
  next a =>
    have m := print_up u.1 h a q
    have d := h.ready _ _ _ m.1
    refine ⟨p,d.1,j,d.2.1,m,?_⟩
    change InCyl y (word (get f (S k) s p j))
    rw [h.earlier _ _ _ a.1 _ q _ (refl _),(cp_inj e).2]
    exact z
  exact False.elim (tagged_ne _ e)

theorem timing (u : Computes o f) (v : ∀ i, RootExponent (S i) (g i))
    (h : ∀ k, ∃ E : Entries M, History E f k (g k)) : Timing (emit f g) := by
  intro i ei b n
  rcases casesN i with rfl|⟨k,rfl⟩
  · exact False.elim (ir _ ei)
  obtain ⟨E,l⟩ := h k
  exact ⟨b,_,_,v k,valid u l _,covers u l (leQ n b)⟩

theorem exists_test (u : Computes (IU823FO.bit X) f)
    (h : ∀ k r, RootExponent (S k) r → ∃ E : Entries M, History E f k r) :
    ∃ g : Fn M, Computes (IU823FO.bit X) (emit f g) ∧ Timing (emit f g) ∧
      ∀ i, RootExponent (S i) (g i) := by
  obtain ⟨g,t,w⟩ := exponentPC (IU823FO.bit X)
  exact ⟨g,emitPC u t,timing u w (fun k => h _ _ (w k)),w⟩

theorem avoids (z : MartinLof X Y) (u : Computes (IU823FO.bit X) f)
    (h : ∀ k r, RootExponent (S k) r → ∃ E : Entries M, History E f k r) :
    ∃ g : Fn M, (∀ i, RootExponent (S i) (g i)) ∧
      ∃ a, ∀ k, a ≤ k → ∀ m, ¬Printed (emit f g) k m Y := by
  obtain ⟨g,v,t,c⟩ := exists_test u h
  exact ⟨g,c,eventual_timing z v t⟩
end Schedule.Clock

end MartinLR.Grid
