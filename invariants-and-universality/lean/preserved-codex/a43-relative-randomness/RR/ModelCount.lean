import RR.ModelEngine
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

variable {U V Z : N M → Prop}

theorem segment_card (n : N M) : Card (fun i => i < n) n :=
  Lists.card (f:=id) ⟨fun _ _ _ _ e => e,fun i =>
    ⟨fun h => ⟨i,h,rfl⟩,by rintro ⟨j,l,rfl⟩;exact l⟩⟩
    (graph_exists (Num.norm (V.root M)))

theorem tally_union (u : LocalPred M U) (v : LocalPred M V) (z : LocalPred M Z)
    (e : ∀ j, j < n → Z j → U j ∨ V j) :
    tally Z n ≤ plus (tally U n) (tally V n) := by
  apply union_count (tally_card z _) (tally_card u _) (tally_card v _)
    (fun i => (u i).and (i.lt (Num.const _))) (fun i => (v i).and (i.lt (Num.const _)))
  exact fun j h => (e j h.2 h.1).imp (fun q => ⟨q,h.2⟩) (fun q => ⟨q,h.2⟩)

theorem tally_cover (u : LocalPred M U) (v : LocalPred M V)
    (e : ∀ j, j < n → U j ∨ V j) :
    n ≤ plus (tally U n) (tally V n) := by
  apply union_count (segment_card _) (tally_card u _) (tally_card v _)
    (fun i => (u i).and (i.lt (Num.const _))) (fun i => (v i).and (i.lt (Num.const _)))
  exact fun j h => (e j h).imp (fun q => ⟨q,h⟩) (fun q => ⟨q,h⟩)

theorem tally_reliable {p : Prop}
    (u : LocalPred M U) (v : LocalPred M V) (z : LocalPred M Z)
    (g : ∀ j, j < n → ¬ U j → ¬ V j → (Z j ↔ p))
    (l : plus (tally U n) (tally V n) < k)
    (h : plus (plus (tally U n) (tally V n)) k ≤ n) :
    k ≤ tally Z n ↔ p := by
  constructor
  · intro a
    apply byContradiction
    intro b
    refine nlt (ll a (tally_union u v z ?_)) l
    intro j t r
    exact or_iff_not_imp_left.mpr fun q => byContradiction fun s => b ((g j t q s).mp r)
  intro a
  rcases total k (tally Z n) with w|w
  · exact w
  have d : LocalPred M (fun j => U j ∨ V j) := fun i => (u i).or (v i)
  have t := tally_cover d z (n:=n) fun j r => by
    by_cases c : U j ∨ V j
    · exact Or.inl c
    exact Or.inr ((g j r (fun x => c (.inl x)) (fun x => c (.inr x))).mpr a)
  exact (nlt (ll h (ll t (monoL _ (tally_union u v d fun _ _ => id)))) (strictR _ w)).elim

end Listing
end RR.Internal
