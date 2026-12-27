import I8111Action

/-! One uniform policy using a fixed alphabet order at every possible announcement. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Zero
universe u
variable {M : Model.{u}}
open Classical Phase
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T : Tree M} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


theorem uniform_policy (o : Ordered T L) (v : Strategy (arena c k) True s)
    (j : Fixed.Shared c k s A z a Q w f) :
    ∃ B F J, Policy c k s A z a Q w f B F (region T P Q) (rankGraph T P Q)
      (selector T P Q L) L J := by
  obtain ⟨B,F,d⟩ := uniform_setup o v j
  have e := exact_graph T P k s Q w f (region T P Q) (selector T P Q L) L
  have legal (h) (b : M.mem h (turns T True M.omega)) :
      OptionAt T h (localRule T P k L s Q w f h) := by
    obtain ⟨node,r,_⟩ := (turns_iff _ _ _ _).mp b
    unfold localRule chooseAt
    split
    next g =>
      have l := g.2.2.1
      obtain ⟨safe,pending,neg⟩ := g.exact d.region
      split
      next a => exact (d.locked_choice node g.2.1 l (neg.mpr a) r).1
      next a =>
        split
        next b => exact (d.safe_choice g.2.1 l (safe.mpr ⟨a,b⟩) r).1
        next b => exact (d.pending_choice (pending.mpr ⟨a,b⟩) l r).1
    split
    next t => exact early_legal (d.region.tree.sub _ d.stem) t
    obtain ⟨_,ord,p,i⟩ := o
    exact (select_spec (T:=T) ord p i node).1
  refine ⟨B,F,_,d,o,e,e.maps (fun h u => (legal h u).1),fun h u => ?_⟩
  rw [e.get u]
  exact (legal h u).2

theorem late (j : Fixed.Shared c k s A z a Q w f)
    (l : ask k < depth T h) (e : cut h (ask k) = cut A (ask k))
    {s' : M.obj} (matchZ : read M s' z = read M s z) :
    action T P k L s' h = localRule T P k L s' Q w f h := by
  unfold action
  rw [ite_eq_right (fun b => nlt b l)]
  dsimp only
  rw [e,j.readback.inverse,matchZ,j.readback.chosen,snd_pair,fst_pair,
    ← j.readback.successor,← j.readback.stem]

end IU8111DC.TreeGame.Challenge.Zero
