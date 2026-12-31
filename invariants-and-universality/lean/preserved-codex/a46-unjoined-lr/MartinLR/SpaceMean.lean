import MartinLR.SpaceBands
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Space
open MartinLR.Time
open Classical Computes
open MartinLR.Hyp (Full)
open FirstJump.Majorants.Internal
open FirstJump.Majorants.Internal.L2 (list)
open FirstJump.Internal.Shifted (tables AE)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open MartinLR.Distribution MartinLR.Rates
open MartinLR.Recovery.Hidden
open FirstJump.Coding.Internal
open Rounding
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

open MartinLR.Signed (pad schedule orderGrid pad_def)
open MartinLR.Tables (sizeAt rateAt)
open MartinLR.Tables (entry)
variable {o : N M} {G₀ : Real M → N M}
open Signed (frozen order_def order_majorant)
open Weighted (Ordering)
open FirstJump.Internal.Shifted (fubini_out fubini_in)
open RR.Internal.Consumer RR.Internal.Chart

variable {a₁ a₂ b₁ b₂ t₁ t₂ f₁ f₂ : N M}
open MartinLR.Steady (FixedStage SpatialStatement)

theorem band_cross (v : Brackets f) (b : Cube f) (r : L2.Band f i (S (S (S p))) l x)
    (u : plus l (S (S (S p))) ≤ k) (y : plus l (S (S (S p))) ≤ k') :
    Cross (L2.approx f i k k x) k (L2.approx f i k' k' x) k' p := by
  have A {k k' : N M} (u : plus l (S (S (S p))) ≤ k) (w : k ≤ k') :
      Cross (L2.approx f i k k x) k (L2.approx f i k' k' x) k' p := by
    have z := grid_pair v b r (ll (leQ ..) u) (ll (leP ..) u) w
    apply Time.normalize (Recovery.Triangle.fill w) (p0 k')
    rw [stretch_zero]
    exact z
  rcases total k k' with t|t
  · exact A u t
  exact cross_sym (A y (le_of_lt t))

theorem approx_cross (u : Cross a i b j k) :
    L2.Approx (stretch a j) (stretch b i) k (pow (plus i j)) := by
  rw [Cross,stretch_dist] at u
  exact ⟨ll (to_distance _ _) (monoR _ u),
    ll (to_distance _ _) (monoR _ (by rw [distance_symm];exact u))⟩

theorem mean_close (a : Measured G) (b : Measured V) (u : Window w G) (v : Window w V)
    (s : ∀ x, G x ≤ pow q) (t : ∀ x, V x ≤ pow q)
    (e : Thin (fun x => ¬L2.Approx (G x) (V x) (S (plus p l)) (pow q)) (S (plus p l)))
    (r : Real M) :
    stretch (distance (Energy.cond (list w) G l r) (Energy.cond (list w) V l r)) p ≤
      pow (plus q w) := by
  let P := fun x => ¬L2.Approx (G x) (V x) (S (plus p l)) (pow q)
  have d : Region M P := by
    intro Γ A X x
    let y := stretchD (a x) (Num.const (S (plus p l)))
    let z := stretchD (b x) (Num.const (S (plus p l)))
    exact ((y.le (z.add (Num.const _))).and (z.le (y.add (Num.const _)))).neg
  have o : Local w P := by
    intro x y z
    unfold P
    rw [u _ _ z,v _ _ z];exact id
  have H := first_moment (list w) a b d o e s t (fun _ h => not_not.mp h)
  let R := fun x => distance (G x) (V x)
  have c : Measured R := fun x => absD (a x) (b x)
  have y : Window w R := by
    intro x y z
    unfold R
    rw [u _ _ z,v _ _ z]
  have f : distance (Energy.cond (list w) G l r) (Energy.cond (list w) V l r) ≤
      Energy.cond (list w) R l r := by
    apply RR.Internal.Energy.dist_bound
    · exact conditional_mono a b c (fun _ => to_distance _ _) _ _ _
    apply conditional_mono b a c
    intro x
    unfold R
    rw [distance_symm]
    exact to_distance _ _
  apply ll (stretch_mono _ (ll f (cond_bound c y l r)))
  rw [←stretch_assoc,comm l p]
  rw [Shift.times_comm,power_left] at H
  rw [pow,stretch_assoc 1 q w]
  exact H

theorem conditional_cross (a : Measured G) (b : Measured V)
    (u : Window w G) (v : Window w V)
    (s : ∀ x, G x ≤ pow k') (t : ∀ x, V x ≤ pow k)
    (e : Thin (fun x => ¬Cross (G x) k' (V x) k (S (plus p l))) (S (plus p l)))
    (r : Real M) :
    stretch (distance (stretch (Energy.cond (list w) G l r) k)
      (stretch (Energy.cond (list w) V l r) k')) p ≤ pow (plus (plus k' k) w) := by
  let F := fun x => stretch (G x) k
  let H := fun x => stretch (V x) k'
  have g : Measured F := fun x => stretchD (a x) (Num.const _)
  have f : Measured H := fun x => stretchD (b x) (Num.const _)
  have z : Window w F := fun _ _ h => congrArg (fun y => stretch y k) (u _ _ h)
  have h : Window w H := fun _ _ h => congrArg (fun y => stretch y k') (v _ _ h)
  have y (x) : F x ≤ pow (plus k' k) := by
    rw [pow,stretch_assoc]
    exact stretch_mono _ (s x)
  have i (x) : H x ≤ pow (plus k' k) := by
    rw [comm,pow,stretch_assoc]
    exact stretch_mono _ (t x)
  have c := mean_close (l:=l) (p:=p) g f z h y i
    (e.sub (fun _ j u => j (approx_cross u))) r
  have R (U : Real M → N M) (b : Measured U) (j : N M) :
      Energy.cond (list w) (fun x => stretch (U x) j) l r =
        stretch (Energy.cond (list w) U l r) j :=
    avg_scale (G:=fun x => U (patch l r x)) (fun x => b (patchD (Num.const _) (RV.const _) x)) _ _
  unfold F H at c
  rwa [R G a,R V b] at c

end MartinLR.Space
