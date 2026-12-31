import MartinLR.Grid.Density
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule
open Computes
variable {U W X Y : Real M}

theorem powerPC {o : Fn M} (p : Computes o f) : Computes o (fun i => pow (f i)) :=
  p.loop (s:=fun _ _ a => ev a) (kon 1) (ident.right.right.add ident.right.right)

theorem group (h : pow a ≤ k) :
    ∃ i, pow (a+i) ≤ k ∧ k < pow (S (a+i)) := by
  have e : ∃ i, k < pow (S (a+i)) :=
    ⟨k, tll (natLTpow k) (mpow (ll (leQ a k) (le_of_lt (next _))))⟩
  obtain ⟨i,g,v⟩ := Machine.least (P:=fun i => k < pow (S (a+i)))
    ((Num.const _).lt (powD ((Num.const _).add (Num.norm (V.root M))).s)) e
  refine ⟨i,?_,g⟩
  rcases casesN i with rfl|⟨i,rfl⟩
  · rwa [show a+0 = a from p0 _]
  have t := v i (next _)
  rw [show a + S i = S (a+i) from ps _ _]
  exact (total _ _).resolve_right t

def band (U : Real M) (n m i : N M) := Hit U (pow m+i) n

theorem bandD (U : Real M) (n m : N M) : SeqDef M (band U n m) :=
  fun i w => hitD (RV.const _) ((Num.const _).add i) (Num.const _) w

def Grouped (U : Real M) (n a i : N M) := Rows (band U n (a+i)) (pow (a+i))

theorem groupedD (U : Real M) (n a : N M) : SeqDef M (Grouped U n a) := by
  intro Γ A I J i w
  let b := powD ((Num.const a).add i)
  let j := Num.norm (V.last A)
  exact D.exN ((j.lt b.up).and
    (hitD (RV.const U) (b.up.add j) (Num.const n) w.up))

def Price (U : Real M) :=
  ∀ m k, pow m ≤ k → ∀ n, pow (S m+m) * IU821FO.charge U k n ≤ pow n

theorem paid (c : Price U)
    (h : ∀ j w, Mark W j w → ∃ k, pow (S j) ≤ k ∧ Mark U k w) : IU8114.Budget W := by
  intro j n
  apply geom_cover (hit_count W j n) (hit_pred _ _ _) (groupedD U n (S j))
  · rintro i x ⟨k,_,p⟩
    exact hit_level p
  · intro i
    let m := S j+i
    have z : plus (S j) (S i) = S m := ps _ _
    rw [z]
    apply scaled_sum (bandD U n m) (fun _ _ p => hit_level p)
    intro k _
    rw [←power_left,mul_eq,plus_eq]
    exact c m _ (leP _ k) n
  · rintro x ⟨z,rfl,t,d,t',y⟩
    obtain ⟨k,hk,v⟩ := h _ _ t'
    obtain ⟨i,w,r⟩ := group hk
    obtain ⟨b,e⟩ := apart w
    refine ⟨i,b,?_,z,rfl,t,d,?_,y⟩
    · rw [e,twoS,plus_eq,show ∀ y : N M, 2*y = y+y from fun _ => by grind] at r
      grind only
    · rwa [←plus_eq,←e]

def tail (f : Fn M) (s : N M) :=
  if pow (S (lo s)) ≤ lo (hi s) then f (hi s) else 0

theorem tailPC {o : Fn M} (a : Computes o f) : Computes o (tail f) :=
  (Check.le (powerPC ident.left.succ) ident.right.left).choose (a.ap ident.right) (kon 0)

theorem tail_mark (h : Enumerates f U) (v : Enumerates (tail f) W) (j w : N M) :
    Mark W j w ↔ ∃ k, pow (S j) ≤ k ∧ Mark U k w := by
  rw [v]
  simp only [tail,lo_cp,hi_cp]
  constructor
  · rintro ⟨i,e⟩
    split at e
    · rename_i l
      exact ⟨lo i,l,(h _ _).mpr ⟨hi i,by rwa [full_pair]⟩⟩
    exact (tagged_ne _ e).elim
  rintro ⟨k,l,g⟩
  obtain ⟨i,v⟩ := (h _ _).mp g
  exact ⟨cp k i,by simp only [lo_cp,ite_eq_left l,v]⟩

/-- Native Solovay tail test. Every sufficiently late event is avoided.
    This needs only a computable enumerator and the k^(-2) price bound. -/
theorem eventual (z : MartinLof X Y) (a : Computes (IU823FO.bit X) f)
    (h : Enumerates f U) (c : Price U) : ∃ i, ∀ k, i ≤ k → ¬OpenAt U k Y := by
  have b := tailPC a
  obtain ⟨W,t⟩ := represents b.1
  obtain ⟨j,v⟩ := z _ _ b t (paid c (fun j w => (tail_mark h t j w).mp))
  refine ⟨pow (S j),?_⟩
  rintro k hk ⟨w,m,g⟩
  exact v ⟨w,(tail_mark h t _ _).mpr ⟨k,hk,m⟩,g⟩
end Schedule

end MartinLR.Grid
