import RR.ModelSignalCost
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

open Trial
variable {α β γ δ ε ι : Fn M} {p q R : Op M} {g : Real M → Real M}

variable {J : Bi M} {G : Real M → Prop} {t v : N M}

def Yes (J : Bi M) (i : N M) := High J (lo i) (sample (hi i)) (lo (hi i))

theorem yesD (u : BiD J) (i : Num A I) : D A (fun z => Yes J (I z)) :=
  highD u i.lo (sampleD i.hi) i.hi.lo

theorem false_marks (ad : AD M) (u : BiD J) (z : ev (ninth M) ≤ d)
    (sol : Solves c p q R) (a : Calibrates r (eight (pow d)) R g J G)
    (g₀ : Field (fun x => (g x).v)) (g₁ : Region M G) :
    Thin (fun x => ∃ i, G x ∧ ¬Yes J (lo i) ∧ answer r d c R i (visible g x)) (S (eighth M)) := by
  apply thin_sum ad
  · exact fun i x => (g₁ x).and (((yesD u i.lo).neg).and
      ((answer_test r d sol).definition i (visible_map g₀ x)))
  intro i
  by_cases v : Yes J (lo i)
  · exact empty_price (fun _ t => t.2.1 v) _
  apply (low_error ad u z sol a (s:=allowance i) (refl _) v).sub
  exact fun _ t => ⟨t.1,t.2.2⟩

theorem missed_marks (ad : AD M) (u : BiD J) (z : ev (ninth M) ≤ d)
    (sol : Solves c p q R) (a : Calibrates r (eight (pow d)) R g J G)
    (g₀ : Field (fun x => (g x).v)) (g₁ : Region M G) :
    Thin (fun x => ∃ i, G x ∧ Yes J i ∧ ¬says r d c R i (visible g x)) (S (eighth M)) := by
  apply thin_sum ad
  · exact fun i x => (g₁ x).and ((yesD u i).and
      ((says_test r d sol).definition i (visible_map g₀ x)).neg)
  intro i
  by_cases y : Yes J i
  · obtain ⟨j,h⟩ := high_error (k:=plus (S (eighth M)) (S i)) z sol a y
    let k := plus j (eighth M)
    have t : S (plus (S (eighth M)) (S i)) ≤ allowance (cp i k) :=
      monoS (monoR _ (monoS (cpL _ _)))
    have e : k ≤ allowance (cp i k) :=
      ll (cpR _ _) (ll (.inr (next _)) (ll (leQ _ _) (.inr (next _))))
    apply (h _ t e).sub
    intro x g
    refine ⟨g.1,fun v => g.2.2 ⟨k,?_⟩⟩
    rw [answer,lo_cp]
    exact v
  exact empty_price (fun _ t => y t.2.1) _

/-- The same positive program reads all bits of the fixed parameter on a
common domain, using only the input-output graph as enumeration oracle. -/
theorem forward_marks (ad : AD M) (u : BiD J) (z : ev (ninth M) ≤ d)
    (sol : Solves c p q R) (a : Calibrates r (eight (pow d)) R g J G)
    (g₀ : Field (fun x => (g x).v)) (g₁ : Region M G) :
    ∃ T : Op M, Thin (fun x => G x ∧ Listing.run T (visible g x) ≠ parameter J) (eighth M) := by
  obtain ⟨T,h⟩ := says_test r d sol
  refine ⟨T,?_⟩
  have l := false_marks ad u z sol a g₀ g₁
  have m := missed_marks ad u z sol a g₀ g₁
  apply (l.either m).sub
  rintro x ⟨t,e⟩
  apply Classical.byContradiction
  intro j
  apply e
  apply Real.by_mem
  intro i
  rw [←bit_one,←bit_one,run_spec,←h,parameter_bit u]
  constructor
  · rintro ⟨k,s⟩
    apply Classical.byContradiction
    intro q
    exact j (.inl ⟨cp i k,t,by rw [lo_cp];exact q,s⟩)
  exact fun v => Classical.byContradiction (fun p => j (.inr ⟨i,t,v,p⟩))

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
