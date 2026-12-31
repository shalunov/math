import MartinLR.Weave
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Time
open Classical Computes Hyp
open FirstJump.Majorants.Internal
open FirstJump.Majorants.Internal.L2 (list)
open FirstJump.Internal.Shifted (tables AE)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open MartinLR.Distribution MartinLR.Rates
open MartinLR.Recovery.Hidden
open FirstJump.Coding.Internal
open Rounding (distance distance_symm to_distance)
open RR.Internal.Listing.Lottery.Grid (digit digit_get digitD draw_design)
universe u
variable {M : Model.{u}} {x y z r s t m P E : Real M}
variable {a b c d e i j n q g w k l p h L B d' k' : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z : Γ → Real M} {I J K I₁ I₂ I₃ I₄ I₅ : Γ → N M}
variable {f u₀ t₀ : Fn M} {K₀ : Real M} {v₀ : Full K₀}
variable {F : Real M → M.obj} {β Δ u : Real M → Real M}
variable {G V : Real M → N M} {H : N M → Real M → N M → Fn M}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5800
variable {a' b' : N M}

theorem cancel {a b : N M} (k : N M) (e : stretch a k = stretch b k) : a = b := by
  apply anti <;> apply cancel_stretch (n:=k) <;> rw [e] <;> exact refl _

theorem avg_scale (y : Measured G) (p j : N M) :
    avg p (fun r => stretch (G r) j) = stretch (avg p G) j :=
  sum_scale (measured_in (list p) y) _ _

theorem avg_const (p j : N M) : avg p (fun _ => j) = stretch j p :=
  power_left _ _

theorem avg_grow (a : Measured G) (w : Window k G) (j : N M) (x : Real M) :
    avg (plus k j) G = stretch (avg k G) j := by
  have v := Rates.rescale a j w (zle _) x
  rwa [cond_zero,cond_zero] at v

theorem splice (x : Real M) (a : Measured G) (w : Window p G) (h : j ≤ p) :
    avg p (Energy.cond (list p) G j) = stretch (avg p G) p := by
  have u := Signed.tower (c:=list j) (b₀:=list p) a w (zle _) x
  rw [cond_zero,cond_zero,power_left] at u
  obtain ⟨t,b⟩ := apart h
  have v := avg_grow (cm (list p) a j) (cw (list p) G j) t x
  rw [←b] at v
  rw [v]
  change stretch (Energy.mass (list j) (Energy.cond (list p) G j)) t = _
  change Energy.mass (list j) (Energy.cond (list p) G j) = stretch (avg p G) j at u
  rw [u,←stretch_assoc,←b]

theorem patch_agree (l : N M) (x : Real M) (p : Agree r t k) :
    Agree (patch l x r) (patch l x t) k := by
  intro i h
  rw [patch_bit,patch_bit]
  split
  · rfl
  exact p _ h

theorem split_avg (a : Measured G) (w : Window (ev k) G) :
    avg (ev k) G = avg k (fun x => avg k (fun y => G (join y x))) := by
  rw [weave a w]
  exact exchange (T:=fun i j => G (join (atm k i) (atm k j)))
    (fun i j => a ((pointD (list k) i).join (pointD (list k) j))) _ _

def unpack (G : Real M → N M) (s r t : Real M) := G (join (join r t) s)

theorem triple (a : Measured G) (w : Window (ev (ev p)) G) :
    avg (ev (ev p)) G =
      avg (ev p) (fun s => avg p (fun r => avg p (unpack G s r))) := by
  rw [split_avg a w]
  apply congrArg (avg (ev p))
  funext s
  exact weave (G:=fun r => G (join r s)) (fun y => a (y.join (RV.const s)))
    (fun _ _ v => w _ _ (join_local v (fun _ _ => rfl)))

def refresh (j : N M) (x t : Real M) :=
  join (join (pairPart (pairPart x)) (patch j (seedPart (pairPart x)) t)) (seedPart x)
def refreshed (p j : N M) (G : Real M → N M) (x : Real M) :=
  avg p (fun t => G (refresh j x t))

theorem refreshD (j : N M) (x : RV C X) (t : RV C Y) :
    RV C (fun z => refresh j (X z) (Y z)) :=
  ((pairD (pairD x)).join (patchD (Num.const _) (seedD (pairD x)) t)).join (seedD x)

theorem refreshedM (a : Measured G) (p j : N M) : Measured (refreshed p j G) := by
  intro Γ A X x
  apply Energy.massD (list p) (f:=fun z t => G (refresh j (X z) t))
  exact a (refreshD j x.up (pointD _ (Num.norm (V.last _))))

theorem refreshedW (w : Window (ev (ev p)) G) (j : N M) : Window (ev (ev p)) (refreshed p j G) := by
  intro x y v
  apply congrArg (avg p)
  funext t
  have q := pair_agree v (refl _)
  apply w
  refine join_local (join_local (pair_agree q (refl _)) ?_) (seed_agree v (refl _))
  intro i h
  rw [patch_bit,patch_bit]
  split
  · exact seed_agree q (refl _) i h
  rfl

end MartinLR.Time
