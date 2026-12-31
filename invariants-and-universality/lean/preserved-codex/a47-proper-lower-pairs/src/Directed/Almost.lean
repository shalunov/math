import Directed.Packing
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

theorem Packing.bill (s : Packing g L n (S k)) {E F : N M → Prop}
    (d : LocalPred M E) (e : LocalPred M F)
    (a : tally g n E = tally g n F)
    (y : Thin (fun X => E (IU823FO.tab n (L X))) (S k)) :
    Thin (fun X => F (IU823FO.tab n (L X))) k := by
  apply ((s.paid d e a y).either s.skips).sub
  intro X v
  by_cases h : s.core X
  · obtain ⟨i,w,l,p,_,t⟩ := h
    rw [s.hit _ _ _ l p t] at v
    exact .inl ⟨i,w,l,p,v,t⟩
  exact .inr h

theorem Transport.prefix_cost (t : Transport g T₀) (d : DrawD L) (l : ∀ X, Range g (L X))
    (s : Packing g L n (S k)) {E : N M → Prop} (e : LocalPred M E)
    (y : Thin (fun X => E (IU823FO.tab n (L X))) (S k)) :
    Thin (fun X => E (IU823FO.tab n (T₀ (L X)))) k := by
  let u := t.reorder n
  let F := fun w => E (imageWord T₀ n w)
  have f : LocalPred M F := fun i => e ((FnV.fixed u.internal).call i)
  apply (s.bill (F:=F) e f (u.preserve e).symm y).sub
  intro X p
  unfold F
  rwa [t.realizes (d.inside X) (l X)]

theorem Transport.drawD (t : Transport g T₀) (d : DrawD L) :
    DrawD (fun X => T₀ (L X)) := fun x => t.coded (d x)

/-- Transferring an arbitrary full-event statement requires only binary
packings at finite precision. The target predicate need not be internal.
Two precision levels pay for the two open errors and the remainder,
one more for the increasing exhaustion. -/
theorem Transport.ae (ad : AD M) (t : Transport g T₀) (d : DrawD L)
    (l : ∀ X, Range g (L X)) (s : ∀ n k, Nonempty (Packing g L n k))
    {F : Fn M → Prop} (h : AE (fun X => F (L X))) : AE (fun X => F (T₀ (L X))) := by
  intro k
  obtain ⟨U,C,p,u⟩ := visible ad d (S (S (S k)))
  obtain ⟨E,v,y⟩ := h (S (S (S k)))
  obtain ⟨V₀,b₀⟩ := solo_open (P:=OpenAt E (S (S (S k))))
    (fun x => openD (RV.const _) (Num.const _) x) (by
      intro x u
      obtain ⟨m,r⟩ := (covered _ _ _).mp u
      exact ⟨m,fun z e => stage_open z (stageL _ _ _ x z e r)⟩)
  let W := fun n X => missing L U V₀ n (IU823FO.tab n (T₀ (L X)))
  have w : ChoiceDef M W := fun i x => missingD d _ _ i (i.tab (t.coded (d x)))
  have z : nested W := fun r X => missing_mono d (t.inside (d.inside X)) r
  have a (n : N M) : Thin (W n) (S k) := by
    let q := Classical.choice (s n (S (S k)))
    have f : LocalPred M (missing L U V₀ n) := fun i => missingD d _ _ (Num.const _) i
    apply t.prefix_cost d l q f
    have e : Thin (OpenAt E (S (S (S k)))) (S (S (S k))) := ⟨E,v,fun _ => id⟩
    apply (p.either e).sub
    intro X r
    exact (r X rfl).imp_right (b₀ X).mp
  apply (FirstJump.Internal.Estimates.nested_price ad w z a).sub
  intro X b
  exact compact_image d (t.inside (d.inside X)) u (fun x r => (b₀ x).mpr (y x r)) b

end Product

end Directed
