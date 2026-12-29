import RR.ModelWalkPrefix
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

theorem boxPC (b : N M) (u : Computes (Null M) α) (v : Computes (Null M) β) :
    Check (Null M) (fun i => Box (α i) b (β i)) := by
  have q : Computes (Null M) (fun i => tab (α i) (look (β i))) :=
    Computes.tab (r:=fun i => look (β i)) u ((v.ap ident.left).look ident.right)
  exact (Check.eq v q).both
    (checkEvery (T:=fun i j => look (β i) j < b)
      (Check.lt ((v.ap ident.left).look ident.right) (kon _)) u)

theorem tokens_iff (b n z : N M) (f : Fn M) :
    tokens b n f z ↔ Box n b (lo z) ∧ S (hi z) ≤ f (lo z) := by
  constructor
  · rintro ⟨w,j,v,t,rfl⟩
    rw [lo_cp,hi_cp]
    exact ⟨v,Sle.mpr t⟩
  exact fun t => ⟨_,_,t.1,Sle.mp t.2,(full_pair _).symm⟩

theorem voting_iff {T : N M → Prop} (t : LocalPred M T) (v : Card T m) (k : N M) :
    (∃ j, k ≤ tally T j) ↔ k ≤ m := by
  constructor
  · rintro ⟨j,h⟩
    exact ll h ((tally_card t j).subset v (fun _ p => p.1))
  obtain ⟨j,t'⟩ := v.bounded
  exact fun h => ⟨j,ll h (v.subset (tally_card t j) (fun x a => ⟨a,t' x a⟩))⟩

theorem word_vote {L : N M → Real M → Fn M} (b : N M)
    (v : Computes (Null M) α) (g : Computes (Null M) β)
    (u : ∀ i x, Inside (L i x))
    (t : Test (fun i x => S (hi (hi i)) ≤ L (lo i) x (lo (hi i)))) :
    Test (fun i x => β i ≤ totalWords b (α i) (L i x)) := by
  let F := fun i j x => tokens b (α i) (L i x) j
  have y : Test (fun i => F (lo i) (hi i)) :=
    ((test_check (boxPC b (v.ap ident.left) ident.right.left)).both t).congr
      (fun i x => (tokens_iff _ _ _ _).symm)
  let T := fun i j x => β i ≤ tally (fun z => F i z x) j
  have a : Test (fun z => T (lo z) (hi z)) := by
    apply Test.vote (F:=fun z => F (lo z)) _ ident.right (g.ap ident.left)
    apply (y.pre (ident.left.left.pair ident.right)).congr
    intro j x
    simp only [lo_cp,hi_cp]
  exact (Test.ex (F:=T) a).congr (fun i x =>
    voting_iff (y.sectionD (F:=F) i x) (tokens_card b (α i) (u _ _)) _)

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
