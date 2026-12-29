import RR.ModelCubeLimit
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

def slack (M : Model.{u}) : N M := ev 1

/-- The two endpoints of a single positive query witness need not be
adjacent. The allowance of two ticks applies to the input grid. -/
def Near (a b p x n : N M) :=
  stretch a n ≤ plus (stretch x p) (stretch (slack M) p) ∧
  stretch x p ≤ plus (stretch b n) (stretch (slack M) p)

theorem slack_tick (n : N M) : stretch (slack M) n = ev (pow n) :=
  stretch_add 1 1 n

theorem sample_near (s : Stage f n z) (i : a < n) (b : t < places n)
    (u : Enclosed g a p (value f n z a) (depth n)) :
    Near (lo (g (cp a p))) (hi (g (cp a p))) p (look (look z t) a) n := by
  have e : value f n z a ≤ plus (stretch (look (look z t) a) (stepSize n)) (ev (places n)) ∧
      stretch (look (look z t) a) (stepSize n) ≤ plus (value f n z a) (ev (places n)) :=
    s.2 a i t b
  have d := stretch_mono p e.1
  have c := stretch_mono p e.2
  rw [places,← slack_tick,stretch_add,stretch_swap _ (stepSize n),stretch_swap _ (stepSize n)] at d c
  unfold Enclosed depth at u
  rw [stretch_assoc,stretch_assoc _ n] at u
  constructor
  · apply cancel_stretch (n:=stepSize n)
    rw [stretch_add]
    exact ll u.1 d
  apply cancel_stretch (n:=stepSize n)
  rw [stretch_add]
  exact ll c (monoL _ u.2)

def fuzz (M : Model.{u}) : N M := ev (slack M)

theorem fuzz_cap (h : t ≤ n) (p : N M) :
    stretch (ev (stretch (slack M) t)) p ≤ stretch (stretch (fuzz M) p) n := by
  rw [fuzz,ev,← stretch_add,stretch_swap]
  obtain ⟨j,e⟩ := apart h
  rw [e,stretch_assoc _ t]
  exact Radius.grows _ _

theorem near_join (h : t ≤ n) (u : Near a b p x n) (v : Near c d t x n) :
    stretch a t ≤ stretch (plus d (fuzz M)) p := by
  have e := stretch_mono t u.1
  have r := stretch_mono p v.2
  rw [stretch_add,stretch_swap a,stretch_swap x,stretch_swap (slack M)] at e
  rw [stretch_add,stretch_swap d] at r
  have y := ll e (monoL _ r)
  rw [add_assoc,← stretch_add (stretch (slack M) t)] at y
  apply cancel_stretch (n:=n)
  rw [stretch_add,stretch_add]
  exact ll y (monoR _ (fuzz_cap h p))

theorem near_join_rev (h : t ≤ n) (u : Near a b p x n) (v : Near c d t x n) :
    stretch c p ≤ plus (stretch b t) (stretch (fuzz M) p) := by
  have e := stretch_mono p v.1
  have r := stretch_mono t u.2
  rw [stretch_add,stretch_swap c,stretch_swap x] at e
  rw [stretch_add,stretch_swap b,stretch_swap (slack M)] at r
  have y := ll e (monoL _ r)
  rw [add_assoc,← stretch_add (stretch (slack M) t)] at y
  apply cancel_stretch (n:=n)
  rw [stretch_add]
  exact ll y (monoR _ (fuzz_cap h p))

end RR.Internal.Cubical
