import RR.ModelPriceFlip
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

namespace Energy
variable {F H : Real M → N M} {c : Coins m} {Y : Γ → Real M} {r : Rays M}

local instance : Std.Associative (@plus M) := ⟨add_assoc⟩
local instance : Std.Commutative (@plus M) := ⟨comm⟩
local instance : Std.Associative (@times M) := ⟨fun a b c => (Grid.chain a b c).symm⟩
local instance : Std.Commutative (@times M) := ⟨times_comm⟩
variable {U W₁ : Real M → N M}

open Reading Path
variable {B V₀ a₀ : Real M} {b d h C w l : N M} {I K : Γ → N M} {X Z : Γ → Real M}

variable {T Z₀ : Real M → Prop}

theorem section_approx (e : ∀ y, T y → ∃ i, sectionAt B a₀ m i x y) (k : N M) :
    ∃ j, Thin (fun y => T y ∧ ¬sectionAt B a₀ m j x y) k := by
  let P := fun i => sectionAt B a₀ m i x
  have t : ChoiceDef M P := fun i y => sectionD B a₀ m i (RV.const _) y
  have l (i) : Local i (P i) := sectionL _ _ _ _ _
  have u : nested P := fun h _ p => ⟨p.1,rect_up h p.2⟩
  have a : Overt (discarded P) := by
    rintro y ⟨j,v⟩
    exact ⟨j,fun z g => ⟨j,l j y z g v⟩⟩
  obtain ⟨W,r⟩ := solo_open (discardedR t) a
  obtain ⟨s,h⟩ := close_open W k
  let Q := fun j y => s ≤ j ∧ (stage W 0 s y → P j y)
  have q : ChoiceDef M Q := fun i y => ((Num.const _).le i).and
    ((stageD (RV.const _) (Num.const _) (Num.const _) y).imp (t i y))
  have v (j) : Local j (Q j) := fun y z g h => ⟨h.1,fun b =>
    l j y z g (h.2 (stageL W 0 s z y (fun i w => (g _ (tll w h.1)).symm) b))⟩
  have c (y) : ∃ j, Q j y := by
    by_cases b : stage W 0 s y
    · obtain ⟨j,f⟩ := (r _).mp (stage_open _ b)
      exact ⟨plus s j,leP _ _,fun _ => u (leQ _ _) _ f⟩
    exact ⟨s,refl _,fun a => (b a).elim⟩
  obtain ⟨j,w⟩ := bounded_stage q v
    (fun _ _ g y a => ⟨ll a.1 g,fun b => u g y (a.2 b)⟩) c
  exact ⟨j,h.sub (fun y g => ⟨(r y).mpr (e _ g.1),fun b => g.2 ((w y).2 b)⟩)⟩

theorem section_debit (u : Region M T) (v : Local h T)
    (p : Price T Z₀ b 1) (e : ∀ y, Z₀ y → ∃ i, sectionAt B a₀ m i x y) :
    ∃ j, Debit j (size T j) (rowCount B a₀ m j x) b (S 1) ∧ h ≤ j := by
  obtain ⟨l,t⟩ := section_approx e (boost (plus b 0))
  let j := plus h l
  have r : Thin (fun y => Z₀ y ∧ ¬sectionAt B a₀ m j x y) (boost (plus b 0)) :=
    t.sub fun _ g => ⟨g.1,fun a => g.2 ⟨a.1,rect_up (leQ _ _) a.2⟩⟩
  have a := price_compare p u (v.upward (leP h l)) (sectionR _ _ _ _ _) (sectionL _ _ _ _ _)
    (empty_price (fun _ g => g.2 g.1) _) r
  rw [p0,stretch_zero] at a
  exact ⟨j,a,leP _ _⟩

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
