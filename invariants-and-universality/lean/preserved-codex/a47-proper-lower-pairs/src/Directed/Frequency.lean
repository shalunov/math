import Directed.Expand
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

variable {E : N M → Prop} {F : Real M → Prop}

/-- A strict dyadic margin turns an integer population estimate into an
open cover. The discarded binary cells pay for the second half of it. -/
theorem finite_cover (e : LocalPred M E) (v : stretch (tally g n E) (S k) ≤ totalWords g n) :
    Thin (fun X => E (IU823FO.tab n (expand g X))) k := by
  let s := Classical.choice (packings g n (S k))
  have h : Thin (s.fills E) (S k) := by
    apply Reading.clopen_thin (s.fillsD e) (s.fillsL E)
    rw [s.fills_size e,times_comm,scale_times,times_comm]
    exact ll (Energy.left_mono s.width v) (ll (leP _ _) (.inl s.fit))
  apply (h.either s.skips).sub
  intro X w
  by_cases y : s.core X
  · obtain ⟨i,u,l,p,_,t⟩ := y
    rw [s.hit _ _ _ l p t] at w
    exact .inl ⟨i,u,l,p,w,t⟩
  exact .inr y

theorem finite_price (f : Region M F) (l : Local m F)
    (e : LocalPred M E) (v : stretch (tally g n E) (S (S k)) ≤ totalWords g n)
    (h : AE (fun X => F X → E (IU823FO.tab n (expand g X)))) :
    stretch (size F m) k ≤ pow m := by
  apply clopen_price f l
  apply ((finite_cover e v).either (h (S k))).sub
  intro X w
  by_cases p : E (IU823FO.tab n (expand g X))
  · exact .inl p
  exact .inr fun q => p (q w)

/-- Alphabet labels can be inspected by a nonzero cyclic shift. -/
def Moves (g : Arithmetic M) (r : N M) :=
  ∀ i, ∃ x, x < g.size (cell r i) ∧ g.project (cp r x) ≠ 0

def observe (g : Arithmetic M) (prime : Fn M) (r i : N M) (Y : Real M) (w : N M) :=
  ∀ j, j < i → At Y j (negRow g prime r (IU823FO.look w) j)

theorem observeD (g : Arithmetic M) (prime : Fn M) (r : N M) (Y : Real M)
    (a : Num A p) (b : Num A q) :
    D A (fun z => observe g prime r (p z) Y (q z)) := by
  apply D.allN
  let j := Num.norm (V.last A)
  let u := b.up.look (((Num.const r).cp j).cp (Num.const 0))
  let x := (FnV.fixed g.projectPC.inside).call ((Num.const r).cp u)
  exact (j.lt a.up).imp (atD (RV.const _) j
    (Num.cond (x.eq (Num.const 0)) (Num.const 0) ((Num.const _).cut x)))

theorem observe_family (g : Arithmetic M) (prime : Fn M) (r : N M) (Y : Real M)
    (i : N M) : LocalPred M (observe g prime r i Y) :=
  fun w => observeD g prime r Y (Num.const i) w

theorem graph_unique {a b : N M} (u : At Y j a) (v : At Y j b) : a = b :=
  (v a).mp ((u a).mpr rfl)

theorem negative_inj (l : i < k) (m : j < k) (v : minus k i = minus k j) : i = j := by
  have w (i j : N M) (a : i < k) (b : j < k) (e : minus k i = minus k j) : ¬i < j := by
    intro h
    have t : 0 < j := llt (zle _) h
    have u := ((minus_spec b).2).resolve_left (fun z => nlt (ll (leP j _) (.inl z)) t)
    have p := strictR (minus k i) h
    rw [comm _ i,comm _ j,e,u] at p
    rcases (minus_spec a).2 with r|r
    · rw [e] at r
      have y : minus k j = 0 := anti (ll (leQ _ _) (.inl r)) (zle _)
      rw [y,p0] at u
      exact ne_of_lt b u
    rw [e] at r
    exact ne_of_lt p r
  exact anti ((total _ _).resolve_right (w _ _ m l v.symm)) ((total _ _).resolve_right (w _ _ l m v))

end Product

end Directed
