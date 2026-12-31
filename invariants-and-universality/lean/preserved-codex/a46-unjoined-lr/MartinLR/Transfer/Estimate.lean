import MartinLR.Transfer.MeanStep

/-! An internally quantified inequality. The codes range over all
model-finite observations through length k, including conditional means. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 330000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy

namespace Register
variable {K : Real M} {U W : N M → Prop} {i j r k l m n h y : N M} {f b g o : Fn M}

open CDF.Kernel
variable {T T' Y R X Z : Real M} {I J : Γ → N M} {X' Y' : Γ → Real M}

variable {a b' u q t : N M} {P Q : Fn M} {W' : N M → Fn M}
  {F : Real M → N M}
open Mesh
variable {G : Real M → N M} {d θ μ s s' t' : N M} {L L' : Real M → Real M → Prop}
  {c : Coins r} {D E : Γ → N M}

def observe (k a : N M) (Y : Real M) := look a (Cyl Y k)

theorem observeD (k : N M) (a : Num A I) (x : RV A X') :
    Num A (fun i => observe k (I i) (X' i)) := a.look (cylD x (Num.const _))

theorem observeW (k a : N M) : Window k (observe k a) := by
  intro _ _ e
  unfold observe
  rw [cyl_eq e]

theorem observeM (k a : N M) : Measured (observe k a) :=
  fun x => observeD k (Num.const _) x

theorem coding (e : Measured F) (w : Window k F) :
    ∃ a, observe k a=F := by
  let P := fun i x => x=F (sample i)
  have t : SeqDef M P := fun i x => x.eq (e (sampleD i))
  obtain ⟨a,h⟩ := (tabulate t (S (lastWord k))).mp (fun _ _ => ⟨_,rfl⟩)
  refine ⟨a,?_⟩
  funext X
  exact (h _ (ltS.mpr (level_le k _ ⟨X,rfl⟩))).trans
    (w X _ (agreeCyl (sample_mem (Cyl X k)))).symm

def Estimate (c : Coins r) (k : N M) (L : Real M → Real M → Prop) (s t : N M) :=
  ∀ (a μ p q : N M), (∀ X Y, L X Y →
    a*(observe k q Y*observe k q Y) ≤ μ*observe k p X) →
    s*(a*(Energy.mass c (observe k q)*Energy.mass c (observe k q))) ≤
    t*(μ*(Energy.mass c (observe k p)*r))

theorem Estimate.bound (u : Estimate c k L s t)
    (e : Measured F) (z : Window k F) (e' : Measured G) (z' : Window k G)
    (p : ∀ X Y, L X Y → a*(F Y*F Y) ≤ μ*G X) :
    s*(a*(Energy.mass c F*Energy.mass c F)) ≤ t*(μ*(Energy.mass c G*r)) := by
  obtain ⟨q,rfl⟩ := coding e z
  obtain ⟨b,rfl⟩ := coding e' z'
  exact u _ _ _ _ p

theorem obsMass (c : Coins r) (k : N M) (a : Num A I) :
    Num A (fun z => Energy.mass c (observe k (I z))) :=
  Energy.massD c (f:=fun z => observe k (I z))
    (observeD k a.up (pointD c (Num.norm (V.last A))))

def RelD (L : N M → Real M → Real M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {I : Γ → N M} {X Y : Γ → Real M},
    Num A I → RV A X → RV A Y → IU823FO.D A (fun z => L (I z) (X z) (Y z))

theorem estimateD {L : N M → Real M → Real M → Prop}
    (c : Coins r) (k : N M) (v : RelD L) (i : Num A I) (s : Num A D) (t : Num A E) :
    IU823FO.D A (fun z => Estimate c k (L (I z)) (D z) (E z)) := by
  let a := Num.norm (V.last A)
  let μ := Num.norm (V.last A.up)
  let p := Num.norm (V.last A.up.up)
  let q := Num.norm (V.last A.up.up.up)
  apply IU823FO.D.allN
  apply IU823FO.D.allN
  apply IU823FO.D.allN
  apply IU823FO.D.allN
  apply IU823FO.D.imp
  · apply allR
    apply allR
    let x := RV.view (V.last A.up.up.up.up)
    let y := RV.view (V.last A.up.up.up.up.up)
    let f := observeD k q.up.up y
    exact (v i.up.up.up.up.up.up x.up y).imp
      ((timesD a.up.up.up.up.up (timesD f f)).le
        (timesD μ.up.up.up.up (observeD k p.up.up.up x.up)))
  let f := obsMass c k q
  exact (timesD s.up.up.up.up (timesD a.up.up.up (timesD f f))).le
    (timesD t.up.up.up.up (timesD μ.up.up (timesD (obsMass c k p.up) (Num.const _))))

theorem diagonal (c : Coins r) (k : N M) (s : N M) (u : ∀ X, L X X) :
    Estimate c k L s s := by
  intro a μ p q f
  exact mul_lle _ (Comparison.plain (measured_in c (observeM k p))
    (measured_in c (observeM k q)) (fun _ _ => f _ _ (u _)))

end Register
end MartinLR.Transfer
