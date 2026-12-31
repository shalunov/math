import MartinLR.Grid.Bounds
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 320000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B V F G H R : Fn M}

open IU8114.Finite
theorem pairBit (b : Computes (IU823FO.bit w) B) (i : Computes (IU823FO.bit w) V) :
    Computes (IU823FO.bit w) (fun z => IU823FO.bit (join w (sample (B z))) (V z)) := by
  have d := (compDiv (IU823FO.bit w)).ap i
  apply (d.right.ifz ((Computes.self (bitIn w)).ap d.left) (samplePC b d.left)).cong
  intro z
  rcases parity (V z) with ⟨j,l|l⟩
  · simp only [l,div_even,lo_cp,hi_cp,ite_true]; exact (join_spec w _ j).1.symm
  · simp only [l,div_odd,lo_cp,hi_cp,ite_eq_right nz]; exact (join_spec w _ j).2.symm

theorem verify (b : Computes (IU823FO.bit w) B) (t : Computes (IU823FO.bit w) V) :
    Check (IU823FO.bit w) (fun z => Verified (join w (sample (B z))) (V z)) := by
  have u := Computes.tab (r:=fun z => IU823FO.bit (join w (sample (B z)))) t.left
    (pairBit (b.ap ident.left) ident.right)
  apply (Joint.table_check u t).congr
  intro z
  exact (Joint.verified_local (t:=V z) (agreeCyl (sample_mem (Cyl (join w (sample (B z))) (lo (V z)))))).symm

theorem cross (e : N M) (b : Computes (IU823FO.bit w) B)
    (p : Computes (IU823FO.bit w) F) (a : Computes (IU823FO.bit w) G)
    (s : Computes (IU823FO.bit w) V) :
    Check (IU823FO.bit w) (fun z => Cross (join w (sample (B z))) e (F z) (G z) (V z)) := by
  unfold Cross
  apply checkSome _ s
  apply Check.both (verify (b.ap ident.left) ident.right)
  apply checkSome _ (s.ap ident.left)
  apply checkSome _ (s.ap ident.left.left)
  exact (rowPC ident.left.left.right (kon e) ident.left.right ident.right).both
    (Check.lt (shiftPC (a.ap ident.left.left.left) ident.left.right)
      (shiftPC ident.right (p.ap ident.left.left.left)))

theorem earliest (e : N M) (b : Computes (IU823FO.bit w) B)
    (p : Computes (IU823FO.bit w) F) (a : Computes (IU823FO.bit w) G)
    (s : Computes (IU823FO.bit w) V) :
    Check (IU823FO.bit w) (fun z => First (join w (sample (B z))) e (F z) (G z) (V z)) :=
  (cross e b p a s).both
    (checkEvery (T:=fun i j => ¬Cross (join w (sample (B i))) e (F i) (G i) j)
      (cross e (b.ap ident.left) (p.ap ident.left) (a.ap ident.left) ident.right).neg s)

def Probe (U : Real M) (e d a s t : N M) :=
  if Cross U e d a s then First U e d a t else t = 0

theorem probe_exists (U : Real M) (e d a s : N M) : ∃ t, Probe U e d a s t := by
  unfold Probe
  by_cases h : Cross U e d a s
  · obtain ⟨t,b⟩ := first_exists ⟨s,h⟩
    exact ⟨t,by rw [ite_eq_left h];exact b⟩
  exact ⟨0,by rw [ite_eq_right h]⟩

theorem unique_first {t' : N M} (u : First U e d a t) (v : First U e d a t') : t = t' := by
  rcases total t t' with (l|l)|l
  · exact l
  · exact False.elim (v.2 _ l u.1)
  exact False.elim (u.2 _ l v.1)

theorem probe_spec (u : Probe U e d a s t) :
    (t ≠ 0 → First U e d a t ∧ t ≤ s) ∧
    (∀ r, First U e d a r → r ≤ s → t = r) := by
  unfold Probe at u
  split at u
  next h =>
    exact ⟨fun _ => ⟨u,(total _ _).resolve_right fun y => u.2 _ y h⟩,
      fun _ v _ => unique_first u v⟩
  next h => exact ⟨fun b => False.elim (b u),fun _ v y => False.elim (h (cross_mono v.1 y))⟩

def Probes (w : Real M) (e : N M) (f : Fn M) :=
  ∀ X : Real M, ∀ s d a, Probe (join w X) e d a s (f (cp (Cyl X s) (cp d a)))

theorem probe_program (w : Real M) (e : N M) :
    ∃ f : Fn M, Computes (IU823FO.bit w) f ∧ Probes w e f := by
  let P := fun z t => Probe (join w (sample (lo z))) e (lo (hi z)) (hi (hi z)) (lo (lo z)) t
  have chk : Check (IU823FO.bit w) (fun z => P (lo z) (hi z)) := by
    have b := ident (o:=IU823FO.bit w) |>.left.left
    have v := cross e b ident.left.right.left ident.left.right.right b.left
    have u := earliest e b ident.left.right.left ident.left.right.right ident.right
    have j := Check.eq (o:=IU823FO.bit w) ident.right (kon 0)
    unfold Check at u j ⊢
    apply (v.choose u j).cong
    intro z
    dsimp only [P,Probe]
    split <;> rfl
  obtain ⟨f,c,r⟩ := choose_check (P:=P) chk (fun _ => probe_exists _ _ _ _ _)
  refine ⟨f,c,fun X s d a => ?_⟩
  have z := r (cp (Cyl X s) (cp d a))
  simp only [P,lo_cp,hi_cp,show lo (Cyl X s) = s from lo_tab _ _] at z
  have h := agreeCyl (sample_mem (Cyl X s))
  unfold Probe at z ⊢
  rw [tape_cross h (refl s) w]
  split at z
  next t =>
    have y := (total _ _).resolve_right fun l => z.2 _ l t
    rw [ite_eq_left t]
    exact (first_local h y w).mpr z
  next t => rw [ite_eq_right t];exact z
end Schedule.Replay
end MartinLR.Grid
