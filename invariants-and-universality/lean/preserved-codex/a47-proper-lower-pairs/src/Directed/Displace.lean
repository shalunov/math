import Directed.Frequency
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

variable {g : Arithmetic M} {D₀ : Design M}

variable {L : Real M → Fn M} {T₀ : Fn M → Fn M}

variable {h₀ p₀ a₀ b₀ c₀ : N M}

variable {prime : Fn M}
def displace (g : Arithmetic M) (i t : N M) (x : Fn M) (j : N M) :=
  if j = i then g.mul (cp i (cp 1 (cp t (x i)))) else x j

theorem displace_transport (l : t < g.size i) : Transport g (displace g i t) := by
  constructor
  · intro Γ A x a
    let j := Num.norm (V.last A)
    let z := (Num.const i).cp ((Num.const 1).cp ((Num.const t).cp (a.up.call (Num.const i))))
    exact Num.cond (j.eq (Num.const i)) ((FnV.fixed g.mulPC.inside).call z) a
  · intro x j _ p
    unfold displace
    split
    · subst j
      exact g.closed _ _ _ _ (refl _) l p
    exact p
  intro x y j _ _ p q _
  simp only [displace]
  split
  · subst j
    constructor
    · intro h
      have u := g.divR _ _ _ _ (refl 1) l p
      rw [h,g.divR _ _ _ _ (refl _) l q] at u
      exact u.symm
    intro h
    rw [h]
  exact Iff.rfl

theorem displaced (c : Cyclic g prime) (v : hi r ≤ 1) (l : t < g.size (cell r i))
    (p : g.project (cp r t) ≠ 0) (a : x₀ (cell r i) < g.size (cell r i)) :
    negRow g prime r x₀ i ≠ negRow g prime r (displace g (cell r i) t x₀) i := by
  let x := x₀ (cell r i)
  let y := g.mul (cp (cell r i) (cp 1 (cp t x)))
  have u : y < g.size (cell r i) := g.closed _ _ _ _ (refl _) l a
  intro e
  simp only [negRow,displace,ite_true] at e
  have z := negative_inj (c.limit r i _ v a) (c.limit r i _ v u) e
  have h := c.law r i _ _ v l a
  change plus (g.project (cp r x)) (g.project (cp r t)) = g.project (cp r y) ∨
    plus (g.project (cp r x)) (g.project (cp r t)) = plus (g.project (cp r y)) (prime r) at h
  rw [←z] at h
  rcases h with h|h
  · exact p (cancel (h.trans (p0 _).symm))
  exact ne_of_lt (c.limit _ _ _ v l) (cancel h)

theorem changed_letter (l : t < g.size (cell r i)) (h : cell r j < n) (w : N M) :
    let u := imageWord (displace g (cell r i) t) n w
    IU823FO.look u (cell r j) = displace g (cell r i) t (IU823FO.look w) (cell r j) :=
  look_tab ((displace_transport l).inside (lookIn w)) h

theorem displacement (c : Cyclic g prime) (v : hi r ≤ 1) (l : t < g.size (cell r i))
    (p : g.project (cp r t) ≠ 0) (k : cell r i < n) (a : Word g n w)
    (o : observe g prime r (S i) Y w) :
    let u := imageWord (displace g (cell r i) t) n w
    observe g prime r i Y u ∧ ¬ observe g prime r (S i) Y u := by
  constructor
  · intro j h
    have q : cell r j < n := llt (cp_mono_left (cp_mono_right (.inr h) r) _) k
    have s : cell r j ≠ cell r i := fun y => ne_of_lt h (cp_inj (cp_inj y).1).2
    rw [negRow,changed_letter l q,displace,ite_eq_right s]
    exact o j (trans h (next _))
  intro u
  have h := graph_unique (o i (next _)) (u i (next _))
  unfold negRow at h
  rw [changed_letter l k] at h
  exact displaced c v l p (a.2 _ k) h

end Product

end Directed
