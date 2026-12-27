import IU631Priorities
import Mathlib.Data.Fintype.Sum
open IU823 IU631
open IU823FO (Model)
open IU631FO (Iso)
open ZFSet (pair)
open InvariantsUniversality.Chapter6
noncomputable section
namespace IU631Final
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
universe u v w
variable {M : Model.{u}} {L : U} {Z : TransitiveZF L}
variable {α : Type v} {β : Type w} {A : Box Z α} {B : Box Z β}
variable {κ : Ordinal.{0}} {h : κ.toZFSet ∈ L} {n : ℕ}


namespace Palette
variable {k : ℕ} (p : Palette Z)

def sample (w : Fin k → QuotM L) (x : QuotM L × QuotM L) :
    Fin k ⊕ Bool → QuotM L
  | .inl i => w i
  | .inr false => x.1
  | .inr true => x.2

theorem bound (hom : Hom Z) (w : Fin k → QuotM L)
    {S : Set (QuotM L)} (s : Full (Q Z) S) :
    ∃ T ⊆ S, Full (Q Z) T ∧ ∃ r, ∀ a ∈ T, ∀ b ∈ T, a ≠ b →
      ∀ x : Three L, (∀ i, (∃ l, x i = w l) ∨ x i = a ∨ x i = b) →
        (p.paint x).2 < r := by
  let F (i : Fin 3 → Fin k ⊕ Bool) (x : QuotM L × QuotM L) :=
    (p.paint (sample w x ∘ i)).2
  have v (i) : Num (PairQ Z) (F i) := by
    have q (j : Fin k ⊕ Bool) : V (PairQ Z) (fun x => (Q Z).c (sample w x j)) := by
      rcases j with a|(_|_)
      · exact V.const ((Q Z).mem (w a))
      · exact V.fst _ _
      · exact V.snd _ _
    have g := p.internal.comp (B:=PairQ Z) (r:=fun x => sample w x ∘ i)
      (pack (Q Z) (f:=fun x => sample w x ∘ i) (fun l => q (i l)))
    exact (V.snd (XO Z) (N Z)).comp (r:=fun x => p.paint (sample w x ∘ i)) g
  obtain ⟨T,u,t,r,hr⟩ := bounded hom s F v
  refine ⟨T,u,t,r,?_⟩
  intro a ha b hb ne x hx
  have e (j) : ∃ i, x j = sample w (a,b) i := by
    rcases hx j with ⟨l,h⟩|h|h
    · exact ⟨.inl l,h⟩
    · exact ⟨.inr false,h⟩
    · exact ⟨.inr true,h⟩
  choose i hi using e
  rw [show x = sample w (a,b) ∘ i from funext hi]
  exact hr a ha b hb ne i

theorem onlyTop (w : Fin k → QuotM L) {T : Set (QuotM L)} {r : ℕ}
    (hr : ∀ a ∈ T, ∀ b ∈ T, a ≠ b →
      ∀ x : Three L, (∀ i, (∃ l, x i = w l) ∨ x i = a ∨ x i = b) →
        (p.paint x).2 < r)
    {u : Three L} (iu : Function.Injective u) (tu : ∀ i, u i ∈ T)
    (x : Three L) (hx : ∀ i, (∃ l, x i = w l) ∨ ∃ j, x i = u j)
    (high : r ≤ (p.paint x).2) : p.paint x = p.paint u := by
  have all (j) : ∃ i, u j = x i := by
    by_contra miss
    have two : ∀ j : Fin 3, ∃ a b : Fin 3, a ≠ b ∧ ∀ i, i ≠ j → i = a ∨ i = b := by
      decide
    obtain ⟨a,b,ne,t⟩ := two j
    refine (not_lt.mpr high) (hr _ (tu a) _ (tu b) (iu.ne ne) x ?_)
    intro i
    rcases hx i with e|⟨l,el⟩
    · exact .inl e
    · have n : l ≠ j := by rintro rfl; exact miss ⟨i,el.symm⟩
      exact .inr ((t l n).imp (fun q => el.trans (congrArg u q))
        (fun q => el.trans (congrArg u q)))
  choose f hf using all
  have inj : Function.Injective f := by
    intro a b e
    apply iu
    rw [hf,hf,e]
  apply p.unordered
  ext y
  rw [bag,bag,ZFSet.mem_range,ZFSet.mem_range]
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨j,rfl⟩ := Finite.surjective_of_injective inj i
    exact ⟨j,congrArg _ (hf j)⟩
  · rintro ⟨i,rfl⟩
    exact ⟨f i,congrArg _ (hf i).symm⟩
end Palette

end IU631Final
