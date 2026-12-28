import IU13BMatchedActual

namespace IU13B1.Clock
open IU13B1.Views
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B1.Derived
variable {b₀ a₀ R₀ X₀ A₀ f₀ : M.obj}

open IU13B1.Projection IU16410.ZFCModel.Bank13B2 IU13B2.Dyadic.Fragment
variable {m Z₀ R₁ X₁ g₀ t₀ Y₀ E₀ ν : M.obj}

open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree
variable {π T₀ ρ s₀ i₀ k₀ p₀ : M.obj}

open IU13B1.Towers IU13B.ModelBT.Wadge.Safety
variable {B₀ V₀ J₀ μ₀ ξ η γ i₁ q₀ z₀ z₁ : M.obj}



def Gap (M : ZFCModel.{0}) (e i k : M.obj) :=
  ¬M.mem k i ∧ ∀ l, M.mem l e → M.mem l i ∨ M.mem k l

def Wait (M : ZFCModel.{0}) (e i B : M.obj) :=
  ∀ k, M.mem k B ↔ M.mem k M.omega ∧ Gap M e i k

theorem waits (M : ZFCModel.{0}) (e i : M.obj) :
    ∃ B, Wait M e i B :=
  M.cut M.omega (push e (M.env i)) (fun s => Gap M (s 1) (s 2) (s 0)) (by unfold Gap; int16410)

theorem finite (hi : M.mem i M.omega) (he : real M e) (fr : frequent M e)
    (w : Wait M e i B) : FiniteSet M B := by
  obtain ⟨j,hj,ij⟩ := fr _ hi
  apply finite_of_le (n := j) _ ((M.laws.power_spec _ _).mp he _ hj)
  apply sub_bound
  intro k hk
  exact (((w _).mp hk).2.2 _ hj).resolve_left
    (fun ji => not_self M _ ((ord_mem M.omega_ord hi).1 _ ji _ ij))

theorem shrinks (hi : M.mem i M.omega) (he : real M e) (no : ¬ M.mem i e)
    (w : Wait M e i B) (v₀ : Wait M e (M.succ i) D) :
    M.mem i B ∧ M.sub D B ∧ ¬M.mem i D := by
  refine ⟨(w i).mpr ⟨hi,not_self M i,?_⟩,?_,?_⟩
  · intro l hl
    rcases M.omega_ord.2.2 _ _ ((M.laws.power_spec _ _).mp he _ hl) hi with eq|r'|s'
    · exact (no (eq ▸ hl)).elim
    · exact .inl r'
    exact .inr s'
  · intro k hk
    obtain ⟨km,lt,tail⟩ := (v₀ k).mp hk
    refine (w k).mpr ⟨km,fun r' => lt ((M.mem_succ _ _).mpr (.inl r')),?_⟩
    intro l hl
    rcases tail l hl with si|ok
    · exact .inl (((M.mem_succ _ _).mp si).resolve_right (fun eq => no (eq ▸ hl)))
    exact .inr ok
  exact fun h' => ((v₀ _).mp h').2.1 ((M.mem_succ _ _).mpr (.inr rfl))

end IU13B1.Clock
