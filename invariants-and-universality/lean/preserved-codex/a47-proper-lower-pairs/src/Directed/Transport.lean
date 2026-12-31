import Directed.Mass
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

/-- A one-step check, with no distributional condition. -/
structure Transport (g : Arithmetic M) (T : Fn M → Fn M) : Prop where
  coded : ∀ {Γ : Type u} {A : Ctx M Γ} {x : Γ → Fn M}, FnV A x → FnV A (fun z => T (x z))
  bound : ∀ x k, Inside x → x k < g.size k → T x k < g.size k
  step : ∀ x y k, Inside x → Inside y → x k < g.size k → y k < g.size k →
    SamePrefix k x y → (T x k = T y k ↔ x k = y k)

def imageWord (T : Fn M → Fn M) (n w : N M) := IU823FO.tab n (T (IU823FO.look w))

variable {T₀ T₁ : Fn M → Fn M}

theorem Transport.inside (e : Transport g T₀) (a : Inside x₀) : Inside (T₀ x₀) :=
  graph_exists ((e.coded (FnV.fixed a)).call (Num.norm (V.root M)))

theorem Transport.in_range (e : Transport g T₀) (a : Inside x₀) (l : Range g x₀) :
    Range g (T₀ x₀) := fun k => e.bound _ _ a (l k)

theorem Transport.forward (e : Transport g T₀) (a : Inside x₀) (b : Inside y₀)
    (l : ∀ k, k < n → x₀ k < g.size k) (p : SamePrefix n x₀ y₀) :
    SamePrefix n (T₀ x₀) (T₀ y₀) := by
  intro k t
  exact (e.step _ _ k a b (l k t) ((p k t) ▸ l k t) (shorter p (.inr t))).mpr (p k t)

theorem Transport.reflect (e : Transport g T₀) (a : Inside x₀) (b : Inside y₀)
    (l : ∀ k, k < n → x₀ k < g.size k) (m : ∀ k, k < n → y₀ k < g.size k)
    (p : SamePrefix n (T₀ x₀) (T₀ y₀)) : SamePrefix n x₀ y₀ := by
  apply D.ind (r:=fun k => k ≤ n → SamePrefix k x₀ y₀) _ _ _ n (refl _)
  · let k := Num.norm (V.root M)
    exact (k.le (Num.const n)).imp (sameD a b k)
  · exact fun _ _ t => (lt0 _ t).elim
  intro k ih h
  have t := tll (next k) h
  have w := ih (.inr t)
  exact next_same w ((e.step _ _ k a b (l k t) (m k t) w).mp (p k t))

theorem Transport.reorder (e : Transport g T₀) (n : N M) :
    Reorder g n (imageWord T₀ n) := by
  constructor
  · let i := Num.norm (V.root M)
    have d : FnV (base M) (fun a => IU823FO.look (asN M a)) := i.up.look (Num.norm (V.last _))
    exact graph_exists ((Num.const n).tab (e.coded d))
  · intro w h
    exact asWord (e.inside (lookIn w)) (fun k t => e.bound _ k (lookIn w) (h.2 k t))
  intro w v h l p
  have t : SamePrefix n (T₀ (IU823FO.look w)) (T₀ (IU823FO.look v)) := by
    intro k q
    exact (look_tab (e.inside (lookIn w)) q).symm.trans
      ((congrArg (fun s => IU823FO.look s k) p).trans (look_tab (e.inside (lookIn v)) q))
  exact h.1.trans ((tab_same (lookIn w) (lookIn v)
    (e.reflect (lookIn w) (lookIn v) h.2 l.2 t)).trans l.1.symm)

theorem Transport.realizes (e : Transport g T₀) (a : Inside x₀) (l : Range g x₀)
    (n : N M) : imageWord T₀ n (IU823FO.tab n x₀) = IU823FO.tab n (T₀ x₀) := by
  symm
  exact tab_same (e.inside a) (e.inside (lookIn _))
    (e.forward a (lookIn _) (fun k _ => l k) (fun _ t => (look_tab a t).symm))


end Product

end Directed
