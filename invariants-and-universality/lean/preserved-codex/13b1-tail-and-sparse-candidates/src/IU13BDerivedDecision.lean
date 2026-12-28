import IU13BDerivedTower

namespace IU13B1.Derived
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
variable {M : ZFCModel.{0}} {X N j A B U a b d f g t R S Y H κ δ l z : M.obj}
set_option maxHeartbeats 2300000

open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Safety
variable {p L D E F B C W T V I x y i u e v μ : M.obj}

def Complete (M : ZFCModel.{0}) (κ W μ : M.obj) :=
  ∀ z, Shape M M.omega z False → ∀ A, M.sub A κ →
    (M.atPair μ z A ↔ M.atPair W z A ∨ ¬∃ B, minus M κ A B ∧ M.atPair W z B)

theorem fill (M : ZFCModel.{0}) (κ W : M.obj) :
    ∃ μ, Complete M κ W μ ∧ Decides M κ μ := by
  obtain ⟨T,_,h⟩ := boards M False
  obtain ⟨μ,l⟩ := M.relate T (M.power κ) (push W (M.env κ))
    (fun s => M.atPair (s 2) (s 0) (s 1) ∨
      ¬∃ B, minus M (s 3) (s 1) B ∧ M.atPair (s 2) (s 0) B) (by unfold minus; int16410)
  have c : Complete M κ W μ := fun z a A s =>
    l.2 z A (h _ a) ((M.laws.power_spec _ _).mpr s)
  refine ⟨μ,c,?_⟩
  intro z a A B s b
  by_cases l₀ : ∃ Y, minus M κ A Y ∧ M.atPair W z Y
  · obtain ⟨Y,t,m⟩ := l₀
    have eq : Y = B := M.laws.ext _ _ (fun x => (t _).trans (b _).symm)
    exact .inr ((c _ a _ (fun _ k => ((b _).mp k).1)).mpr (.inl (eq ▸ m)))
  exact .inl ((c _ a _ s).mpr (.inr l₀))

def Matches (M : ZFCModel.{0}) (κ W z U : M.obj) :=
  ∀ A, M.sub A κ → (M.atPair W z A ↔ M.mem A U)

theorem positive (h : Domain M X N j κ) (k : Fiber M κ j y U)
    (m : M.mem y (M.app j κ)) (c : Complete M κ W μ)
    (a : Shape M M.omega z False) (l : Matches M κ W z U)
    (s : M.sub A κ) (d : M.atPair μ z A) : M.mem A U := by
  rcases (c _ a _ s).mp d with b|b
  · exact (l _ s).mp b
  obtain ⟨B,t⟩ := Emb.difference M κ A
  exact Classical.byContradiction fun n =>
    b ⟨B,t,(l _ (fun _ u => ((t _).mp u).1)).mpr ((differences h k m s t).mpr n)⟩

theorem single_view (a : View M i i x e u v y) (b : View M i i x e u v z) : y = z := by
  obtain ⟨_,_,_,_,_,_,_,p,q,r,s,rfl,rfl,rfl,rfl⟩ := a
  obtain ⟨_,_,_,_,_,_,_,p',q',r',s',rfl,rfl,rfl,rfl⟩ := b
  rw [part_unique p p',part_unique q q',part_unique r r',part_unique s s']

end IU13B1.Derived
