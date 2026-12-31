import MartinLR.Recovery.ProofBits
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

namespace Triangle
open RR.Internal.Rounding RR.Internal.Cubical
variable {p q u v h l L R X Y Z B : N M}
local infixl:65 " +ₙ " => plus
local infixl:70 " *ₙ " => times

open RR.Internal.Reading RR.Internal.Listing.Lottery.Shift
variable {I J K : Γ → N M} {C : Γ → Real M}

open FirstJump.Coding.Internal (Later finite_later Binary)
variable {o R R' u' r' s' y' : Real M} {e g m : N M} {R₀ T Y : Γ → Real M}

/-- A finite signal requires a genuine proof of the bits used by the
inner enumerator. Neither oracle is completed upon divergence. -/
def Signal (o : Real M) (e g n m : N M) (R s y : Real M) :=
  ∃ q w, q ≤ m ∧ w ≤ m ∧ lo (hi (hi q)) ≤ m ∧
    ProofBits (join o R) e (sample w) (lo (lo q)) m ∧
    FirstJump.Internal.Shifted.Trial (join (sample w) s) g n q y

theorem signalD (o : Real M) (e g n : N M) (m : Num A I)
    (R : RV A R₀) (s : RV A T) (y : RV A Y) :
    D A (fun z => Signal o e g n (I z) (R₀ z) (T z) (Y z)) := by
  apply D.exN
  apply D.exN
  let q := (Num.norm (V.last A)).up
  let w := Num.norm (V.last A.up)
  exact (q.le m.up.up).and ((w.le m.up.up).and ((q.hi.hi.lo.le m.up.up).and
    ((proofBitsD ((RV.const o).join R.up.up) e (sampleD w) q.lo.lo m.up.up).and
      (trialD ((sampleD w).join s.up.up) (Num.const g) (Num.const n) q y.up.up))))

theorem signal_extends (p : Signal o e g n m R s y) (l : m ≤ k)
    (a : Agree R R' m) (b : Agree s s' m) (d : Agree y y' m) :
    Signal o e g n k R' s' y' := by
  obtain ⟨q,w,x,v,t,h,f⟩ := p
  exact ⟨q,w,ll x l,ll v l,ll t l,proofBits_local h (join_window (fun _ _ => rfl) a) l,
    trial_local (join_window (fun _ _ => rfl) (b.mono (ll (lo_le _) (ll (lo_le _) x))))
      (d.mono t) f⟩

theorem signal_mono (p : Signal o e g n m R s y) (l : m ≤ k) : Signal o e g n k R s y :=
  signal_extends p l (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

theorem signal_spec (a : Finite.Implements (join o R) e (bit r)) (g n : N M)
    (s y : Real M) : level (join r s) g n y ↔ ∃ m, Signal o e g n m R s y := by
  rw [level,level_iff_trials]
  constructor
  · rintro ⟨q,v⟩
    let w := Cyl r (lo (lo q))
    let L := q +ₙ w +ₙ lo (hi (hi q))
    obtain ⟨m,p⟩ := proofBits_later a (lo (lo q))
    have l : Agree r (sample w) (lo (lo q)) := agreeCyl (sample_mem _)
    refine ⟨L +ₙ m,q,w,ll (ll (leP ..) (leP ..)) (leP ..),
      ll (ll (leQ ..) (leP ..)) (leP ..),ll (leQ ..) (leP ..),?_,
      trial_local (join_window l (fun _ _ => rfl)) (fun _ _ => rfl) v⟩
    intro i h
    rw [←l i h]
    exact p _ (leQ ..) i h
  rintro ⟨m,q,w,_,_,_,p,v⟩
  exact ⟨q,trial_local (join_window (fun i h => (proofBits_sound a p i h).symm)
    (fun _ _ => rfl)) (fun _ _ => rfl) v⟩

end Triangle
end MartinLR.Recovery
