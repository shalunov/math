import CohenInternal.Decay
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

open Reading Listing.Lottery Listing.Lottery.Shift

open IU823FO.Machine (Smallest)

open Representation (indexed)
def Safe (p : Op M) (A X Z : Real M) (e b k : N M) (R : Real M) :=
  ∀ V, Output e (join X R) V → ¬TLe Z (join A V) → Thin (Follows p (join A V) Z k) b

theorem safeD (p : Op M) (A X Z : Real M) (e b : N M) :
    ChoiceDef M (Safe p A X Z e b) := by
  intro Γ C I Y i y
  apply allR
  let v := RV.view (V.last C)
  let t := (RV.const A).join v
  apply D.imp (outputD (Num.const _) ((RV.const _).join y.up) v)
  apply D.imp (D.TLe (RV.const _) t).neg
  apply D.exR
  let u := RV.view (V.last C.up)
  apply D.and (boundD u (Num.const _))
  apply allR
  let r := RV.view (V.last C.up.up)
  apply D.imp _ (openD u.up (Num.const _) r)
  apply D.exN
  exact writesD p t.up.up.up r.up (Num.norm (V.last C.up.up.up))
    (cylD (RV.const _) i.up.up.up.up)

theorem Safe.grow {b : N M} (h : Safe p A X Z e b i R) (l : i ≤ k) :
    Safe p A X Z e b k R :=
  fun V y a => (h V y a).sub fun _ t => Follows.shorten t l

/-- An internally uniform cutoff over the varying forward oracle. Outside
one small exceptional set, all greater depths work simultaneously. -/
theorem uniform_decay (ad : AD M) (den : Density M) (p : Op M) (A X Z : Real M) (e b m : N M) :
    ∃ k, Thin (fun R => ¬Safe p A X Z e b k R) m := by
  apply eventual_all ad (safeD p A X Z e b) (fun l _ h => Safe.grow h l) _ m
  intro R
  by_cases t : ∃ V, Output e (join X R) V ∧ ¬TLe Z (join A V)
  · obtain ⟨V,g,a⟩ := t
    obtain ⟨k,f⟩ := prefix_decay ad den p a b
    refine ⟨k,fun Y y _ => ?_⟩
    have h : Fiber (indexed e) X V R := g
    rw [← h.unique y]
    exact f _ (refl _)
  exact ⟨0,fun V g a => (t ⟨V,g,a⟩).elim⟩

theorem singleton_mask (Z : Real M) (k : N M) :
    ∃ t, lo t = k ∧ ∀ w, Mask (hi t) w ↔ w = Cyl Z k := by
  obtain ⟨m,a⟩ := Finite.mask_of_pred (P:=fun u => u = Cyl Z k)
    (fun u => u.eq (Num.const _)) ⟨S (Cyl Z k),fun _ e => e.symm ▸ next _⟩
  exact ⟨cp k m,lo_cp _ _,by rw [hi_cp];exact a⟩

end CohenWords.Internal
