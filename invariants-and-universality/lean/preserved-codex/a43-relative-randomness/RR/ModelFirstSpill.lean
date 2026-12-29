import RR.ModelCharge
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

variable {E : Real M} {b d t : N M}

def Overflow (r : Rays M) (m t b : N M) :=
  ∃ n, Local n (crowd r m (panel t)) ∧ pow n < stretch (size (crowd r m (panel t)) n) b

theorem no_overflow {r : Rays M} (h : ¬Overflow r m t b) :
    Thin (crowd r m (panel t)) b := by
  obtain ⟨n,u⟩ := crowd_local r m (panelR t) (panelL t)
  exact Reading.clopen_thin (crowdR r m (panelR t)) u
    ((total _ _).resolve_right (fun v => h ⟨n,u,v⟩))

theorem strict_spill (h : ¬Thin (spill (pow d) k (panel t)) (S b)) :
    Overflow (west M) (pow d) t (S (S b)) ∨
    Overflow (north M) k t (plus (S (S (S b))) (S (S (S d)))) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro a
  apply Classical.byContradiction
  intro g
  have z := no_overflow g
  obtain ⟨n,l⟩ := crowd_local (north M) k (panelR t) (panelL t)
  have y := moved_sum (west M) (crowdR _ _ (panelR _)) l z
  apply h
  unfold spill
  rw [eight_pow d]
  exact (no_overflow a).either ((cheaper z (leP _ _)).either y)

def FirstOverflow (d k : N M) (E : Real M) (b : N M) :=
  ∃ i, let t := book (pow d) k E (S b) i
       (∀ j, j ≤ i → Thin (gone (pow d) k E (S b) j) b) ∧
       ¬Thin (gone (pow d) k E (S b) (S i)) b ∧
       stretch (size (panel t) (lo t)) b ≤ pow (lo t) ∧
       (Overflow (west M) (pow d) t (S (S b)) ∨
        Overflow (north M) k t (plus (S (S (S b))) (S (S (S d)))))

theorem first_overflow (q : Bound E (S b))
    (h : ¬Thin (fun x => ¬residue (pow d) k E (S b) x) b) :
    FirstOverflow d k E b := by
  let P := gone (pow d) k E (S b)
  have u : ChoiceDef M P := goneD _ _ _ _
  have bad : ∃ i, ¬Thin (P i) b := by
    apply Classical.byContradiction; intro c
    exact h ((union_price u (fun l => gone_mono _ _ _ _ l)
      (fun i => (goneL _ _ _ _ i).overt)
      (fun i => not_not.mp (fun t => c ⟨i,t⟩))).sub (fun _ t => not_not.mp t))
  obtain ⟨j,s,z⟩ := IU823FO.Machine.least (P:=fun i => ¬Thin (P i) b)
    (thinD u (Num.norm (V.root M)) b).neg bad
  rcases casesN j with rfl|⟨i,rfl⟩
  · exact (s (empty_price (gone0 _ _ _ _) _)).elim
  have w (l) (v : l ≤ i) : Thin (P l) b := not_not.mp (z l (ltS.mpr v))
  refine ⟨i,w,s,clopen_price (panelR _) (panelL _) (w i (refl _)),strict_spill ?_⟩
  intro r
  have g : Thin (stage E (S b) i) (S b) := ⟨E,q,fun x => stage_open x⟩
  exact s ((g.either r).sub fun x t => (goneS _ _ _ _ i x).mp t)

end Shift
end Lottery
end Listing
end RR.Internal
