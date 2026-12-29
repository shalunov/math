import RR.ModelCubeSample
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


open Rounding
variable {u₀ v₀ k₀ i₀ : N M}

theorem as_succ (a : N M) : S a = plus a 1 := by rw [show (1:N M) = S 0 from rfl,ps,p0]

def ticks (M : Model.{u}) := S (fuzz M)
def errorAt (p e : N M) := stretch (stretch (ticks M) p) e
def probeDepth (p e : N M) := plus (ev (ticks M)) (plus p e)

theorem error_small (p e : N M) : plus (errorAt p e) (errorAt p e) < pow (probeDepth p e) := by
  rw [errorAt,← stretch_assoc,← stretch_add,probeDepth,pow,stretch_assoc 1]
  exact stretch_lt _ (depth_large _)

theorem keep_strict (u : a < b) (h : plus r r < pow t)
    (p : x ≤ plus (stretch a t) r) (q : stretch b t ≤ plus y r) : x < y := by
  apply (split_lt _ _).resolve_right
  intro s
  have d := ll q (monoL _ (ll s p))
  rw [add_assoc] at d
  have e := stretch_mono t (Sle.mpr u)
  rw [up_unit] at e
  exact nlt (drop_add (ll e d)) h

theorem improve_left (j : d ≤ S c) (v : stretch a t ≤ stretch (plus d (fuzz M)) p) :
    stretch a t ≤ plus (stretch c p) (stretch (ticks M) p) := by
  rw [← stretch_add]
  refine ll v (stretch_mono _ ?_)
  apply ll (monoL _ j)
  rw [sp,ticks,ps]
  exact refl _

theorem improve_right (j : d ≤ S c)
    (v : stretch c p ≤ plus (stretch b t) (stretch (fuzz M) p)) :
    stretch d p ≤ plus (stretch b t) (stretch (ticks M) p) := by
  apply ll (stretch_mono _ j)
  rw [up_unit,ticks,up_unit,← add_assoc]
  exact monoL _ v

theorem coord_scaled (v : stretch a t ≤ plus (stretch c p) (stretch (ticks M) h))
    (e k : N M) :
    stretch (plus (stretch a e) (stretch k p)) t ≤
    plus (stretch (plus (stretch c e) (stretch k t)) p) (errorAt h e) := by
  have h := stretch_mono e v
  rw [stretch_add,stretch_swap a,stretch_swap c] at h
  rw [stretch_add,stretch_add,stretch_swap k,add_assoc,comm (stretch (stretch k t) p),
    ← add_assoc]
  exact monoL _ h

def warrant (i p a b : N M) :=
  (plus (if sign i = 0 then 0 else stretch b (Chart.exponent i)) (stretch (lo (hi (hi i))) p)) <
    plus (if sign i = 0 then stretch a (Chart.exponent i) else 0) (stretch (lo (hi i)) p)

theorem certified (v : Brackets g) (w : warrant i₀ p a b)
    (u : Near a b p x n)
    (e : t = probeDepth p (Chart.exponent i₀)) (h : t ≤ n)
    (r : Near (lo (g (cp (lo i₀) t))) (hi (g (cp (lo i₀) t))) t x n) :
    bit (record g) i₀ = 1 := by
  have l := improve_left (v.narrow _ _) (near_join h u r)
  have j := improve_right (v.narrow _ _) (near_join_rev h u r)
  have z : plus (errorAt p (Chart.exponent i₀)) (errorAt p (Chart.exponent i₀)) < pow t := by
    rw [e];exact error_small _ _
  refine (recorded v.inside _).mpr ⟨t,(split_lt _ _).resolve_right (fun y =>
    nlt (stretch_mono p y) (keep_strict w z ?_ ?_))⟩
  · unfold debt
    by_cases m : sign i₀ = 0
    · simp only [m,ite_true,zp]
      rw [stretch_swap];exact leP _ _
    simp only [m,ite_false]
    exact coord_scaled j _ _
  unfold credit
  by_cases m : sign i₀ = 0
  · simp only [m,ite_true]
    exact coord_scaled l _ _
  simp only [m,ite_false,zp]
  rw [stretch_swap];exact leP _ _

end RR.Internal.Cubical
