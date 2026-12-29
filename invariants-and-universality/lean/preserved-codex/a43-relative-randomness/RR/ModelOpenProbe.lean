import RR.ModelTestPrice
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

variable {U : Real M → Prop} {b w t d l : N M}

theorem apply_local (p : Op M) (i k : N M) (x : Real M) :
    ∃ n, ∀ y, Agree x y n → ∀ j, j < k →
      bit (applyAt p i x) j = 1 → bit (applyAt p i y) j = 1 := by
  let H := fun j n => ∀ y, Agree x y n →
    bit (applyAt p i x) j = 1 → bit (applyAt p i y) j = 1
  have u : SeqDef M H := by
    intro Γ A J N j n
    apply allR
    let y := RV.view (V.last A)
    exact (agreeD (RV.const _) y n.up).imp
      (((bitD (RV.const _) j.up).eq (Num.const _)).imp
        ((bitD (applyD p (Num.const _) y) j.up).eq (Num.const _)))
  have e (j : N M) (_ : j < k) : ∃ n, H j n := by
    by_cases g : bit (applyAt p i x) j = 1
    · rw [apply_bit] at g
      obtain ⟨w,z,v⟩ := (finite_run _ _ _).mp g
      refine ⟨lo w,fun y a _ => ?_⟩
      rw [apply_bit]
      exact (finite_run _ _ _).mpr ⟨w,z,fun t h => (a _ h.1).symm.trans (v t h)⟩
    exact ⟨0,fun _ _ b => (g b).elim⟩
  obtain ⟨w,z⟩ := Consumer.finite_witness u _ e
  obtain ⟨m,c⟩ := finite_bound (look_in w) k
  exact ⟨m,fun y v j h => z j h y (v.mono (c j h))⟩

def probe (p : Op M) (i k : N M) (U : Real M → Prop) (x : Real M) :=
  U (trim k (applyAt p i x))

theorem probe_inc (p : Op M) (i k : N M) (u : Inc U) : Inc (probe p i k U) := by
  intro x y h
  apply u
  apply trim_inc
  intro j
  rw [apply_bit,apply_bit]
  exact mono p h

theorem probe_open (p : Op M) (i k : N M) (u : Inc U) : Overt (probe p i k U) := by
  intro x a
  obtain ⟨n,g⟩ := apply_local p i k x
  refine ⟨n,fun y h => u _ _ ?_ a⟩
  intro j
  rw [trim_bit,trim_bit]
  split
  next e => exact g y h j e
  exact id

theorem probe_price (p : Op M) (i k : N M) (r : Region M U) (u : Inc U)
    {X Y : Real M → Real M} (h : Discrepancy X Y b d) :
    Price (fun y => U (trim k (applyAt p i (X y))))
      (fun y => U (trim k (applyAt p i (Y y)))) b d :=
  h (probe p i k U) (fun x => r (trimD (Num.const _) (applyD p (Num.const _) x)))
    (probe_inc _ _ _ u) (probe_open _ _ _ u)

variable {A' : Moves M} {B C : Bi M}

def child (A : Moves M) (q : Op M) (B : Bi M) (x : Real M) (i : N M) (y : Real M) :=
  applyAt q i (B (A.T i x) y)

theorem childD (A : Moves M) (q : Op M) (u : BiD B) (x : Real M) :
    FamilyD M (child A q B x) := fun i y => applyD q i (u (A.stepD i (RV.const _)) y)

theorem child_price {q : Op M} {i : N M}
    (u : Discrepancy (B (A'.T i x)) (C (A'.T i x)) b d)
    {p : Coins w} {L K : N M → N M → Real M}
    (s : LawsD L) (v : LawsD K)
    {E : Real M} (a : Thin (OpenAt E 0) (boost (plus b l)))
    (h : ∀ y, ¬OpenAt E 0 y → Matches p n k (child A' q B x) L y ∧
      Matches p n k (child A' q C x) K y) (c : i < n) (e : p.width = plus (plus b l) t) :
    Diff w (stretch (S (stretch d l)) t) (L i) (K i) := by
  intro Z r z
  have g := probe_price q i k r z u
  let X := fun y => Z (sampled p L i y)
  let Y := fun y => Z (sampled p K i y)
  have j : Region M X := fun y => r (sampledD p s (Num.const _) y)
  have f : Region M Y := fun y => r (sampledD p v (Num.const _) y)
  have j' : Local p.width X := fun _ _ w => by unfold X; rw [sampled_eq p L i w]; exact id
  have f' : Local p.width Y := fun _ _ w => by unfold Y; rw [sampled_eq p K i w]; exact id
  have o := price_compare g j j' f f'
    (a.sub fun y b => by
      apply Classical.byContradiction; intro l
      apply b.2
      change Z (trim k (child A' q B x i y))
      rw [← (h y l).1 i c];exact b.1)
    (a.sub fun y b => by
      apply Classical.byContradiction; intro l
      apply b.2
      change Z (K i (Grid.digit p y))
      rw [(h y l).2 i c]
      exact b.1)
  unfold X Y at o
  rw [sampled_count p s r,sampled_count p v r,e] at o
  exact o.unscale

end Shift
end Lottery
end Listing
end RR.Internal
