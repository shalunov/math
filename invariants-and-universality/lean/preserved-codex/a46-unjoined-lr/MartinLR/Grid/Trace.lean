import MartinLR.Grid.Batches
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

namespace Schedule.Clock
open Computes
variable {p s r : N M} {X Y : Real M} {E : Entries M} {o : Fn M}

/-- The chronological reader is allowed to stop at j. The record
    needed at j has no right-crossing field. -/
structure Trace (T : Tree M) (X : Real M) (e k : N M) (f : Fn M) : Prop where
  size : ∀ i, i < T.last → T.len i*pow (T.depth i) = pow T.p*T.root
  wordDepth : ∀ i, i ≤ T.last → lo (T.word i) = T.depth i
  ready : ∀ j, j ≤ T.last → ∃ s p, ∀ i, i ≤ j →
    (tagged (get f (S k) s p i) ↔ T.timely X e i) ∧
    (T.timely X e i → root (get f (S k) s p i) = T.p ∧
      word (get f (S k) s p i) = T.word i)

theorem exponent_unique (a : RootExponent k i) (b : RootExponent k j) : i = j := by
  obtain ⟨x,q,l,rfl⟩ := a
  obtain ⟨y,t,v,rfl⟩ := b
  rcases total x y with (rfl|e)|e
  · rfl
  · exact False.elim (nlt (ll (mpow (Sle.mpr e)) t) l)
  exact False.elim (nlt (ll (mpow (Sle.mpr e)) q) v)

theorem normalized {v w : N M} (l : d ≤ s) (q : v*pow d = w) :
    amount s x * w = pow s*v ↔ amount s x * w = units s d * w := by
  have e := units_eq l
  rw [←q,show units s d*(v*pow d) = (pow d*units s d)*v by grind,e]

theorem trace (u : Computes o f) (h : History E f k (g k))
    (a : RootExponent (S k) (g k)) {T : Tree M} {e : N M} {D : Real M}
    (data : T.Data X Y D e (S k)) (v : Trace T X e k f) :
    T.TimingTrace X e (S k) (emit f g) := by
  intro j b d w
  obtain ⟨s,p,c⟩ := v.ready _ b
  have t := ((c j (refl _)).1).mpr d
  obtain ⟨r,z⟩ := (c j (refl _)).2 d
  have m : T.p ≤ s := by
    obtain ⟨_,_,l,q,_⟩ := h.ready _ _ _ t
    rw [←r]
    exact ll (leP _ _) (ll q l)
  let R := pow T.p*T.root
  have eq : prior f (S k) s p j*R = pow s*mass j T.len (T.timely X e) := by
    unfold prior mass
    have l := amount_in u.1 (S k) s p
    have y := fnProd data.lenIn (pos_in (P:=T.timely X e) data.timelyD)
    rw [←sum_rmul l,←sum_lmul _ y]
    apply sigma_eq (fnProd l (inside_const _)) (fnProd (inside_const _) y)
    intro i hi
    obtain ⟨a,b'⟩ := c i (le_of_lt hi)
    by_cases tim : T.timely X e i
    · have f' := a.mpr tim
      have u' := (h.ready _ _ _ f').2.2.1
      rw [depth,(b' tim).2,v.wordDepth _ (ll (le_of_lt hi) b)] at u'
      rw [bit_eq tim,show T.len i*1 = T.len i from times_one _]
      apply (normalized u' (v.size _ (tll hi b))).mpr
      rw [amount,ite_eq_left f',depth,(b' tim).2,v.wordDepth _ (ll (le_of_lt hi) b)]
    rw [bit_ne tim,amount,ite_eq_right (fun q => tim (a.mp q))]
    grind
  have tag : Print f (S k) s p j (g k) := by
    refine ⟨t,?_⟩
    rw [r,exponent_unique a data.exponent]
    apply (split_lt _ _).resolve_right
    intro q
    have y := mul_rle q R
    rw [show 4*units s T.p*R = pow s*(4*T.root) by
      unfold R
      rw [show 4*units s T.p*(pow T.p*T.root) =
        pow T.p*units s T.p*(4*T.root) by grind,units_eq m],
      show pow T.r*prior f (S k) s p j*R = pow T.r*(prior f (S k) s p j*R) by grind,
      eq,show pow T.r*(pow s*mass j T.len (T.timely X e)) =
        pow s*(pow T.r*mass j T.len (T.timely X e)) by grind] at y
    exact nlt (dropL (pow_pos _) y) w
  exact ⟨cp s (cp p j),by rw [printed,pred_s,ite_eq_left tag,z]⟩
end Schedule.Clock

end MartinLR.Grid
