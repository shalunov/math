import MartinLR.Passage.Approximation
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}
open Shift
open RR.Internal.Listing.Lottery.Shift.Energy (cond)
variable {C e l : N M} {L : Real M → Table M}

variable {W : Process M} {R : Γ → Real M} {r : Real M}

/-- Every sufficiently late surviving cylinder has the same a-bit prefix
as a point in the closed set. -/
theorem represented (B : Real M) (a : N M) :
    ∃ d, ∀ h, d ≤ h → ∀ y, Reading.leftIn B h y →
      ∃ x, Agree y x a ∧ ¬OpenAt B 0 x := by
  let U := fun y => ¬∃ x, Agree y x a ∧ ¬OpenAt B 0 x
  have p : Region M U := by
    intro Γ A Y z
    apply D.neg
    apply D.exR
    let x := RV.view (V.last A)
    exact (agreeD z.up x (Num.const _)).and (openR B 0 x).neg
  have q : Local a U := by
    rintro y y' h e ⟨x,g,u⟩
    exact e ⟨x,fun i v => (h i v).trans (g i v),u⟩
  obtain ⟨d,v⟩ := compact_approx (E:=B) (b:=0) p q
    (fun y e => not_not.mp fun u => e ⟨y,fun _ _ => rfl,u⟩)
  exact ⟨d,fun h l y e => not_not.mp fun u => e (stage_mono l y (v y u))⟩

def readable (B : Real M) (W : Process M) (n l : N M) (r : Real M) :=
  stage B 0 l r ∨ ∀ y, Agree r y l → W n r = W n y

theorem readableD (B : Real M) (u : Scalar W) (n : Num A i) (l : Num A j) (v : RV A R) :
    D A (fun z => readable B W (i z) (j z) (R z)) := by
  apply (stageD (RV.const B) (Num.const 0) l v).or
  apply allR
  let y := RV.view (V.last A)
  exact (agreeD v.up y l.up).imp ((u n.up v.up).eq (u n.up y))

theorem readable_local (B : Real M) (W : Process M) (n l : N M) :
    Local l (readable B W n l) := by
  intro x y g h
  rcases h with b|v
  · exact .inl (stageL _ _ _ _ _ g b)
  exact .inr fun z h => (v y g).symm.trans (v z fun i p => (g i p).trans (h i p))

theorem readable_mono (p : s ≤ t) : readable B W n s r → readable B W n t r :=
  Or.imp (stage_mono p r) fun g y h => g y (h.mono p)

def locallyRead (B : Real M) (W : Process M) :=
  ∀ n x, ¬OpenAt B 0 x → ∃ l, ∀ y, Agree x y l → W n x = W n y

theorem common_depth (u : Scalar W) (v : locallyRead B W) (t : N M) :
    ∃ h, t ≤ h ∧ ∀ i, i < t → ∀ r, readable B W i h r := by
  let P := fun n l => ∀ r, readable B W n l r
  have p : SeqDef M P := by
    intro Γ A i j n l
    apply allR
    exact readableD B u n.up l.up (RV.view (V.last A))
  have b (n : N M) (_ : n < t) : ∃ l, P n l := by
    apply bounded_stage (P:=readable B W n)
      (fun l x => readableD _ u (Num.const _) l x) (readable_local _ _ _)
      (fun _ _ l _ => readable_mono l)
    intro x
    by_cases z : OpenAt B 0 x
    · obtain ⟨l,q⟩ := (covered B x 0).mp z
      exact ⟨l,.inl q⟩
    obtain ⟨l,q⟩ := v n x z
    exact ⟨l,.inr q⟩
  obtain ⟨a,h⟩ := simultaneous p t b (fun _ _ _ k z y => readable_mono k (z y))
  exact ⟨plus t a,leP _ _,fun i l r => readable_mono (leQ _ _) (h i l r)⟩

end MartinLR.Weighted
