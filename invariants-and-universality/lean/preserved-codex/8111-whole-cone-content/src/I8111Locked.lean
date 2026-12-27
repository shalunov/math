import I8111Avoid

/-! Retrospective False lift at the first certified cone. Earlier letters are forced in that cone, with no backward assumption on the raw strategy. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.One
universe u
variable {M : Model.{u}}
open Classical Phase Reachability
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T : Tree M} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}
variable {E K V' Z : M.obj}


theorem Adheres.lock (d : Adheres c k L K s p) (j : Index T P k K)
    (a : Hits M (target c k s) p) : ∃ y, Zero.Lifts c k False s p y := by
  unfold target at a
  obtain ⟨m,h,e⟩ := first_hit d.path a
  let y := chosen T P k K (headTable c k s) (cut p m)
  have cert : Cert T P k (headTable c k s) (cut p m) y := chosen_cert j h
  have l := cert.2.1
  rw [Below,cert.1.1.length (refl _),d.path.depth_eq] at l
  have front : plain y (finish k) = cut p (finish k) :=
    l.2.symm.trans (d.path.1.cut_cut (down m) l.1)
  have b : Frame T P k (headTable c k s) y p := ⟨d.path,cert.1,front⟩
  refine ⟨_,b.complete d.strategy d.early ?_⟩
  intro n r w
  constructor
  · rw [cert.2.2,mem_res]
    refine ⟨d.path.2 _,?_⟩
    rcases total m (S n) with u|u
    · exact .inl (path_order d.path u)
    exact .inr (path_order d.path (le_of_lt u))
  intro turn
  rcases split_lt n m with u|u
  · obtain ⟨o,g,_⟩ := b.own d.strategy r w turn
    rw [cert.2.2] at g
    have v := forced_raw (d.path.2 m) (Challenge.same (d.path.2 _)) (n:=n)
      (by rwa [d.path.depth_eq]) o
    rw [d.path.1.cut_cut (down _) (le_of_lt u),cut_get _ u] at v
    exact (v g).symm
  apply d.via b r w turn
  dsimp only [route]
  rw [ite_eq_left (e n u).1,(e n u).2]

end IU8111DC.TreeGame.Challenge.One
