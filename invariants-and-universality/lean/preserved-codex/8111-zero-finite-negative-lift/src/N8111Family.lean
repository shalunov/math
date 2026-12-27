import N8111Extension

/-! One pair of internal graphs for the fixed negative witness. The domain starts at the witness and contains all of its legal extensions. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Negative
universe u
variable {M : Model.{u}}
open Classical Fixed
set_option maxHeartbeats 3000000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {B F G H J P Q R U W X a b f g h p s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


structure Family (c : ClosedPayoff T P) (k : N M) (s z a Q w f : M.obj)
    (m : N M) (b I J : M.obj) : Prop where
  origin : Origin c k s z a Q w f m b
  answer : Answered c k s z Q w b
  index_graph : Exact M (cone T b) (fun h => (first T P k h).v) I
  index_map : Maps M (cone T b) M.omega I
  lift_graph : Exact M (cone T b) (word T k w b) J
  lift_map : Maps M (cone T b) (arena c k).nodes J
  index_get : ∀ h, M.mem h (cone T b) → read M I h = m.v
  lookup : ∀ h, M.mem h (cone T b) → Lifted c k s z a Q w f m b h (read M J h)
  coherent : ∀ g, M.mem g (cone T b) → ∀ h, M.mem h T.nodes → Below T g h →
    Extends T P k J m b g h
  ordered : ∀ h, M.mem h (cone T b) → ∀ i j : N M, m ≤ i → i ≤ j → j ≤ depth T h →
    cut (read M J (cut h j)) i = read M J (cut h i)
  successor : ∀ g, M.mem g (cone T b) → ∀ x, OptionAt T g x →
    let h := snoc g (depth T g) x
    let y := read M J g
    let attr := M.ordered x (residual T (cert T b) h)
    M.mem h (cone T b) ∧ M.mem attr (alphabet T) ∧
      read M J h = snoc y (depth T g) attr ∧
      M.mem (snoc y (depth T g) attr) (arena c k).nodes ∧
      read M (projectionGraph T P k) (snoc y (depth T g) attr) = h

theorem Origin.family (o : Origin c k s z a Q w f m b) :
    Family c k s z a Q w f m b (indices T P k b) (lifts T k w b) := by
  have r := index_exact T P k b
  have j := lifts_exact T k w b
  refine ⟨o,o.answered,r,r.maps (fun _ _ => (first T P k _).ok),j,j.maps ?_,
    fun _ v => o.index_get v,fun _ v => o.lookup v,fun _ v _ u l => o.extends_history v u l,
    fun _ v _ _ d e l => o.two_cuts v d e l,fun _ v _ e => o.append v e⟩
  intro h v
  obtain ⟨u,l⟩ := (mem_cone _ _ _).mp v
  exact (o.run u l).node

theorem Family.witness_read {I : M.obj} (d : Family c k s z a Q w f m b I J)
    (v : M.mem h (cone T b)) :
    asN M (read M I h) = m ∧ cut h (asN M (read M I h)) = b ∧
    M.mem b Q ∧ M.mem b (missing T P) := by
  rw [d.index_get _ v,asN_v]
  exact ⟨rfl,(d.lookup _ v).prefix_eq,d.origin.inQ,d.origin.found.miss⟩

end IU8111DC.TreeGame.Challenge.Negative
