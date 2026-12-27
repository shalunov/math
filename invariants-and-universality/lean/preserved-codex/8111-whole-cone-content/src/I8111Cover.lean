import I8111Fixing

/-! Assemble the two concrete level systems and both lifts into the original covering type and code bank. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T D : Tree M} {r : Prop} {K : M.obj} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


def closedCover (c : ClosedPayoff T P) (k : N M) (ac : Brief824.Relative.choice M.toSets)
    (o : Zero.Ordered T L) (j : One.Index T P k K) : Cover (arena c k) T where
  node := projectionGraph T P k
  first := Zero.table (arena c k) T True (Zero.action T P k L)
  second := Zero.table (arena c k) T False (One.action c k L K)
  projection := projection c k
  levels := by
    intro r
    by_cases t : r
    · rw [propext (iff_true_intro t),chooseSide,ite_true]
      exact (Zero.action_causal ac o c k).levels ac
    rw [propext (iff_false_intro t),chooseSide,ite_false]
    exact (One.causal o c k K).levels ac
  lift := by
    intro r
    by_cases t : r
    · rw [propext (iff_true_intro t),chooseSide,ite_true]
      intro _ v _ u b
      obtain ⟨y,a,h,p,_⟩ := Zero.global_lift ac o v u b
      exact ⟨y,a,h,p⟩
    rw [propext (iff_false_intro t),chooseSide,ite_false]
    intro _ v _ u b
    obtain ⟨y,a,h,p,_⟩ := One.global_lift ac o j v u b
    exact ⟨y,a,h,p⟩

theorem closed_fixing (ac : Brief824.Relative.choice M.toSets)
    (o : Zero.Ordered T L) (j : One.Index T P k K) (c : ClosedPayoff T P) :
    Fixing (closedCover c k ac o j) (ask k) (inverseGraph T k) := by
  refine ⟨fixing c k,?_⟩
  intro r n l
  by_cases t : r
  · rw [propext (iff_true_intro t)]
    intro s v
    simpa only [Cover.table,closedCover,chooseSide,ite_true] using
      short_push (Zero.action_causal ac o c k) (fun _ _ h => by rw [Zero.action,ite_eq_left h]) ac l v
  rw [propext (iff_false_intro t)]
  intro s v
  simpa only [Cover.table,closedCover,chooseSide,ite_false] using
    short_push (One.causal o c k K) (fun _ _ h => by rw [One.action,ite_eq_left h]) ac l v

structure Resolves (c : ClosedPayoff T P) (k : N M) (d : Cover (arena c k) T) : Prop where
  projection : d.node = projectionGraph T P k
  coded : M.mem d.code (covers (arena c k) T)
  fixed : Fixing d (ask k) (inverseGraph T k)
  pre : preimage d P = payoff T P k
  clopen : (chart (arena c k)).IsOpen ((chart (arena c k)).test (preimage d P)) ∧
    ClosedPayoff (arena c k) (preimage d P)
  lifts : ∀ r s, Strategy (arena c k) r s → ∀ p, Path T p → Follows M r (d.forward r s) p →
    ∃ y, Zero.Lifts c k r s p y

theorem closed_payoff_cover (ac : Brief824.Relative.choice M.toSets)
    (c : ClosedPayoff T P) (k : N M) : ∃ d, Resolves c k d := by
  obtain ⟨α,r,L,m,i,_⟩ := ac T.alphabet
  obtain ⟨β,t,K,v,b,_⟩ := ac (histories T P k)
  have o : Zero.Ordered T L := ⟨α,r,m,i⟩
  have j : One.Index T P k K := ⟨β,t,v,b⟩
  let d := closedCover c k ac o j
  have pre : preimage d P = payoff T P k :=
    M.ext _ _ fun y => (preimage_iff d P y).trans (payoff_iff c k y).symm
  refine ⟨d,rfl,(covers_iff _ _ _).mpr ⟨_,rfl⟩,closed_fixing ac o j c,pre,?_,?_⟩
  · rw [pre]; exact clopen c k
  intro r s a p w g
  obtain ⟨y,h,f,e⟩ := d.lift r s a p w g
  exact ⟨_,Zero.lift_of_project h f e⟩

end IU8111DC.TreeGame.Challenge
