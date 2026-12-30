import FirstJump.Majorants.Internal
import FirstJump.Coding.Internal
/-! Downward rounding at the exact internal Coding grid. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Majorants.Internal.L2
universe u
variable {M : Model.{u}}
open Classical RR.Internal Computes Consumer Chart Listing.Lottery Listing.Lottery.Shift Listing.Lottery.Shift.Energy
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {I J K : Γ → N M} {i j k : N M} {X Y : Γ → Real M}
variable {m n x y z w a c h d l r s t p q : N M} {E b U Z α β : Real M} {f g : Fn M}

variable {F H T U : Real M → N M} {P : Real M → Prop} {c : Coins m}

open FirstJump.Coding.Internal (words words_spec wordsD word dotp GridDef Majorant Later)
variable {lev row : Fn M} {G : Real M → Fn M}

def list (q : N M) : Coins (pow q) := ⟨q,words q,words_spec q⟩

def grid (G : Real M → Fn M) (row : Fn M) (n : N M) (x : Real M) (q i : N M) :=
  approx (G x) (row n) q q (sample (word q i))

def Graph (G : Real M → Fn M) := ∀ {Γ : Type u} {A : Ctx M Γ} {X : Γ → Real M},
  RV A X → FnV A (fun z => G (X z))

def Continuous (G : Real M → Fn M) := ∀ y l, ∃ m, ∀ x, Agree x y m →
  Reads (Chart.record (G y)) (Chart.record (G x)) l

theorem grid_def (v : Graph G) (r : Inside row) : GridDef (grid G row) := by
  intro Γ A i j X h x q
  let w := (wordsD q.up).look (Num.norm (V.last A))
  exact (quoteD (v x.up) ((FnV.fixed r).call h.up) (sampleD w) q.up q.up).lo

theorem dotp_eq (q : N M) (F H : Real M → N M) :
    dotp q (fun i => F (point (list q) i)) (fun i => H (point (list q) i)) =
      dot (list q) H F := rfl

theorem dot_one (c : Coins m) (F : Real M → N M) :
    dot c F (constant 1) = Energy.mass c F := by
  simp only [dot,constant,times_one]

theorem root_estimate (c : Coins m) (v : Brackets g) (u : Coherent g)
    (h p : N M) (l : d ≤ c.width) :
    Energy.mass c (approx g h d p) ≤
      plus (times (lo (quote g h (Listing.blank M) 0 p)) m) (times d m) := by
  have w : Energy.Window 0 (constant (1:N M)) := fun _ _ _ => rfl
  have y := (project c v u h p (constM _) w (zle d) l).2
  have t : approx g h 0 p = constant (lo (quote g h (Listing.blank M) 0 p)) := by
    funext x
    exact approxW g h 0 p x _ (fun i b => (lt0 i b).elim)
  rw [dot_one,dot_one,t,mass_const,mass_const c 1,times_comm 1,times_one] at y
  exact y

theorem compare_scale (c : Coins m) (v : Brackets g) (h d q p : N M) :
    stretch (Energy.mass c (approx g h d q)) p ≤
      stretch (plus (Energy.mass c (approx g h d p)) m) q := by
  let f := approx g h d q
  let t := approx g h d p
  have a : Measured f := approxM v.inside _ _ _
  have b : Measured t := approxM v.inside _ _ _
  have e := Energy.mass_mono (H:=Energy.scale (pow q) (fun x => plus (t x) (constant 1 x))) c (scaleM (pow p) a) (scaleM (pow q) (plusM b (constM 1)))
    (fun x => by
      change times (pow p) (f x) ≤ times (pow q) (plus (t x) 1)
      rw [power_left,power_left,plus_one]
      exact ll (v.coherent (slot h x d) q p) (stretch_mono _ (v.narrow _ _)))
  rw [mass_scale c _ a,mass_scale c _ (plusM b (constM 1)),mass_plus c b (constM 1),
    mass_const,times_comm 1,times_one,power_left,power_left] at e
  exact e

theorem remove_error (u : ∀ p, stretch x p ≤ plus (stretch y p) d) : x ≤ y := by
  apply (total _ _).resolve_right
  intro r
  have a := stretch_mono d (Sle.mpr r)
  rw [Cubical.up_unit] at a
  exact nlt (drop_add (ll a (u d))) (Cubical.depth_large _)

theorem exact_root (c : Coins m) (v : Brackets g) (u : Coherent g)
    (e : Upper g (slot h (Listing.blank M) 0) 1 n) (q : N M) (l : d ≤ c.width) :
    stretch (Energy.mass c (approx g h d q)) n ≤ stretch m q := by
  let err := stretch (stretch (times (S d) m) n) q
  apply remove_error (d:=err)
  intro p
  have a := ll (compare_scale c v h d q p)
    (stretch_mono _ (monoL _ (root_estimate c v u h p l)))
  rw [add_assoc,← timesS] at a
  rw [stretch_swap,stretch_swap _ q]
  apply ll (stretch_mono n a)
  rw [stretch_swap,stretch_add,stretch_add,← mul_stretch]
  apply monoL
  apply stretch_mono
  have z := mul_le (e p) m
  rw [show stretch (1:N M) p = pow p from rfl,power_left] at z
  exact z

theorem dist_of_approx (v : Approx x y k a) :
    stretch (Rounding.distance x y) k ≤ a := by
  have e (x y : N M) (h : x ≤ y) :
      Rounding.distance x y = IU823FO.cut y x := by
    rw [Rounding.distance,(IU823FO.cut_le _ _).mpr h,zp]
  have t {x y : N M} (h : x ≤ y) (r : stretch y k ≤ plus (stretch x k) a) :
      stretch (Rounding.distance x y) k ≤ a := by
    obtain ⟨d,rfl⟩ := apart h
    rw [e _ _ h,Exit.cut_plus]
    rw [stretch_add] at r
    exact drop_add r
  rcases total x y with u|u
  · exact t u v.2
  rw [Rounding.distance_symm]
  exact t (.inr u) v.1

end FirstJump.Majorants.Internal.L2
