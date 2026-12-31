import Directed.Conditional
import Inverse.Receiver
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


variable {I D₀ : M.obj}

theorem readyAtD (Q : Real M) (a : RV A x) (b : RV A y) (c : RV A z) :
    D A (fun w => Inverse.ready Q (x w) (y w) (z w)) := by
  apply D.exR
  let r := RV.view (V.last A)
  exact ((V.degree (a.up.join r)).eq (V.degree c.up)).and
    (configurationD ((RV.const Q).join (b.up.join r)) c.up)

/-- A single tape is used to store the two masks. -/
def maskPlan (Q T W : Real M) :=
  degree (join (fstTape W) (sndTape W)) = degree T ∧
  AE (fun R => ∀ k, Inverse.ready Q T (share (fstTape W) (sndTape W) k) (join T R))

theorem maskPlanD (Q : Real M) : BiRegion M (maskPlan Q) := by
  intro Γ A x y a b
  apply ((V.degree ((fstD b).join (sndD b))).eq (V.degree a)).and
  apply aeD
  apply D.allN
  let i := Num.norm (V.last A.up.up.up)
  let r := RV.view (V.last A.up.up)
  let t := a.up.up.up.up
  let g := b.up.up.up.up
  exact readyAtD Q t (shareD (fstD g) (sndD g) i) (t.join r.up)

def rowMask (M : Model) (D₀ : M.obj) (i k : N M) :=
  share (fstTape (entry M D₀ i)) (sndTape (entry M D₀ i)) k

def Plans (J : Real M → M.obj) (Q : Real M) (I D₀ : M.obj) (n : N M) :=
  ∀ i, i < n → lowerPlan J Q (entry M I i) (fstTape (entry M D₀ i)) (sndTape (entry M D₀ i))

theorem plans (ad : AD M)
    (u : ∀ i, i < n → ∃ U V, lowerPlan J Q (entry M I i) U V) :
    ∃ D₀, Plans J Q I D₀ n := by
  let E := fun i W => i < n → maskPlan Q (entry M I i) W
  have d : ChoiceDef M E :=
    fun i x => (i.lt (Num.const n)).imp (maskPlanD Q (entryD (V.const I) i) x)
  have h (i) : ∃ W, E i W := by
    by_cases e : i < n
    · obtain ⟨U,V,p⟩ := u i e
      refine ⟨join U V,fun _ => ?_⟩
      unfold maskPlan
      rw [fst_join,snd_join]
      exact p.2
    exact ⟨Q,fun l => (e l).elim⟩
  obtain ⟨D₀,w⟩ := real_choice ad d h
  refine ⟨D₀,fun i l => ?_⟩
  obtain ⟨_,_,v⟩ := u i l
  exact ⟨v.1,w i l⟩

theorem ready_marginal {Y : Real M → Real M} (p : lowerPlan J Q T U V) (m : Marginal k Y)
    (i : N M) : AE (fun Z => Inverse.ready Q T (share U V i) (join T (Y Z))) := by
  apply (m.1.both (m.pull (p.marginal i))).mono
  exact fun _ e => readyClosed Q T _ _ _ (join_eq_degree (rfl : degree T = _) e.1.symm) e.2

end Directed
