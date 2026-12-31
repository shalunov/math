import MartinLR.Transfer.Settled

/-! Simulation of all witnessing streams on strict prefixes.
The oracle representative and the stream index can be chosen after
the sign positions and can vary between tapes. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 450000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open RR.Internal RR.Internal.Cubical
namespace Settling
variable {x y z r m U X O : Real M} {i j s n t w : N M} {a b c f : Fn M}

open IU8114.Finite
variable {e l k : N M} {Y : Real M}
  {I J L : Γ → N M} {Z : Γ → Real M}

def heard (O : Real M) (e s i : N M) := ∃ t, t<s ∧ Verified O t ∧ Row t e i 1
def trial (O : Real M) (e s : N M) :=
  tape (fun i => if heard O e s i then 1 else 0)

theorem heardD (x : RV A Z) (e : Num A I) (s : Num A J) (i : Num A L) :
    D A (fun z => heard (Z z) (I z) (J z) (L z)) := by
  let t := Num.norm (V.last A)
  exact D.exN ((t.lt s.up).and ((validD x.up t).and
    (Finite.rowD t e.up i.up (Num.const _))))

theorem trialD (x : RV A Z) (e : Num A I) (s : Num A J) :
    RV A (fun z => trial (Z z) (I z) (J z)) :=
  FnV.tape (Num.cond (heardD x.up e.up s.up (Num.norm (V.last _))) (Num.const _) (Num.const _))

theorem heard_local (h : Agree X Y s) (e i : N M) :
    heard X e s i ↔ heard Y e s i := by
  apply exists_congr
  intro t
  apply and_congr_right
  intro v
  exact and_congr_left' (Joint.verified_local (h.mono (ll (lo_le _) (le_of_lt v))))

theorem trial_bit (X : Real M) (e s i : N M) :
    bit (trial X e s) i=1 ↔ heard X e s i := by
  let j := Num.norm (V.root M)
  have d : Inside (fun i => if heard X e s i then (1:N M) else 0) :=
    graph_exists (Num.cond (heardD (RV.const _) (Num.const _) (Num.const _) j)
      (Num.const _) (Num.const _))
  rw [trial,d.bit_tape]
  by_cases h : heard X e s i <;> simp [h,Ne.symm nz]

def Done (X Y : Real M) (e n s : N M) :=
  ∀ i, i<n → ∃ t, t<s ∧ Verified X t ∧ Row t e i (bit Y i)

theorem runtime (p : TLe Y X) (g : Implements X e (bit Y)) :
    ∃ t, Computes (bit X) t ∧ ∀ n, Done X Y e n (t n) := by
  have c : Check (bit X) (fun u => Verified X (hi u) ∧ Row (hi u) e (lo u) (bit Y (lo u))) :=
    (verifiedPC X ident.right).both (rowPC ident.right (kon _) ident.left (p.ap ident.left))
  obtain ⟨a,d,q⟩ := choose_check (P:=fun i t => Verified X t ∧ Row t e i (bit Y i)) c g.gives
  apply choose_check (P:=Done X Y e)
  · apply checkEvery _ ident.left
    apply checkSome _ ident.left.right
    exact (verifiedPC X ident.right).both
      (rowPC ident.right (kon _) ident.left.right (p.ap ident.left.right))
  intro n
  obtain ⟨s,h⟩ := finite_bound d.1 n
  exact ⟨S s,fun i l => ⟨a i,ltS.mpr (h i l),q i⟩⟩

theorem simulate (g : Implements X e (bit Y))
    (v : Done X Y e n t) (u : t≤s) (h : Agree X O s) :
    Agree (trial O e s) Y n := by
  intro i l
  have eq : bit (trial O e s) i=1 ↔ bit Y i=1 := by
    rw [trial_bit,←heard_local h]
    constructor
    · rintro ⟨_,_,a,b⟩
      exact g.read a b
    intro b
    obtain ⟨z,r,q,c⟩ := v i l
    exact ⟨z,tll r u,q,b ▸ c⟩
  rcases Prediction.two Y i with b|b
  · have z := (Prediction.two (trial O e s) i).resolve_right
      (fun q => (ne_of_lt (show (0:N M)<1 from next _)) (b.symm.trans (eq.mp q)))
    exact z.trans b.symm
  exact (eq.mpr b).trans b.symm


def guess (F : Real M) (e k v : N M) :=
  trial (join F (sample v)) e k

theorem guessD (F : Real M) (e : Num A I) (k : Num A J) (v : Num A L) :
    RV A (fun z => guess F (I z) (J z) (L z)) :=
  trialD ((RV.const F).join (sampleD v)) e k

theorem guesses (ad : AD M) (x : Real M) :
    ∃ k : Fn M, Computes (bit (jump x)) k ∧ (∀ n, n≤k n) ∧
      (∀ j, Thin (late x k) j) ∧
      ∀ r, ¬late x k r → ∀ m F Y, Minimum (join x r) m →
        TLe x F → MartinLof (join F r) m → TLe Y (join F r) →
        ∃ e b, ∀ n, b≤n → ∀ s, k n ≤ s →
          Agree (guess F e (k n) (Cyl r s)) Y n := by
  obtain ⟨k,t,u,v,w⟩ := simultaneous ad x
  refine ⟨k,t,u,v,fun r l m F Y y high p g => ?_⟩
  obtain ⟨e,c⟩ := Finite.compile g
  obtain ⟨a,d,h⟩ := runtime g c
  have f : TLe (join x r) (join F r) := join_le (high.trans (join_l F r)) (join_r F r)
  obtain ⟨b,z⟩ := w r l m (join F r) y f p (fun n j => a n=j)
    (Check.eq (d.ap ident.left) ident.right) (fun _ _ _ y t => y.symm.trans t)
  refine ⟨e,b,fun n q s j => simulate c (h n) (le_of_lt (z n _ q rfl)) ?_⟩
  exact (Energy.join_agree (x:=F) (y:=F) (fun _ _ => rfl)
    (agreeCyl (sample_mem (Cyl r s)))).mono (ll j (leP _ _))

end Settling
end MartinLR.Transfer

