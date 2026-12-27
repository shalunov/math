import I8111Locked

/-! An adhering play with no auxiliary goal lifts using the one defensive announcement at its actual stem. -/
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


theorem Adheres.guard (d : Adheres c k L K s p) (o : Zero.Ordered T L)
    (a : ¬Hits M (target c k s) p) (l : reply k ≤ n) :
    M.mem (cut p n) (guardTree T k (target c k s) (cut p (reply k))) := by
  apply (Positive.defense_iff _ _ _ _ _ _).mpr
  refine ⟨(mem_res _ _ _ _).mpr ⟨d.path.2 n,.inl (path_order d.path l)⟩,?_⟩
  intro i e t
  rw [d.path.depth_eq] at t
  rw [d.path.1.cut_cut (down n) t]
  exact d.outside o a e

theorem preserve_true (q : Second T f Q R) (z : depth T f = finish k)
    (a : Path T p) (e : f = cut p (finish k)) (l : finish k ≤ n)
    (t : ¬Turn False n) (h : M.mem (cut p n) R) (u : M.mem (cut p (S n)) Q) :
    M.mem (cut p (S n)) R := by
  have b : Below T f (cut p n) := by rw [e]; exact path_order a l
  obtain ⟨i,v⟩ := IU821FO.apart b.1
  have r : firstSide (depth T f) = True :=
    propext (iff_of_true (by rw [firstSide,z]; exact Positive.finish_true _) trivial)
  have g := local_turn (depth T f) i
  rw [r,← v,a.depth_eq] at g
  have y : Turn True n := by
    rcases parity n with ⟨j,rfl|rfl⟩
    · rw [turn_even]; trivial
    exact (t ((turn_odd _ _).mpr id)).elim
  have step := q.2.2.2 _ h b i v (g.mp y) _ (a.1.2 _ n.ok)
  rw [a.depth_eq,← a.edge] at step
  exact step u

theorem Adheres.safe (d : Adheres c k L K s p) (o : Zero.Ordered T L)
    (a : ¬Hits M (target c k s) p) : ∃ y, Zero.Lifts c k False s p y := by
  have no := not_seen d.path a
  have out := fun i (l : reply k ≤ i) => d.outside o a l
  unfold target at no out
  let E := headTable c k s
  let f := cut p (reply k)
  let y := response T P k E f
  have v : Legal (arena c k) False (finish k).v E := Legal.trimmed d.strategy (down _)
  obtain ⟨r,front,opt,succ⟩ := successful v (d.path.2 (reply k)) (d.path.depth_eq _) (out _ (refl _))
  have eq := d.use (refl (reply k)) (reply_turn k) (by
    dsimp only [route]
    rw [ite_eq_right (no _),ite_eq_right (out _ (refl _)),ite_eq_left (d.path.depth_eq _)]) opt
  have t : plain y (finish k) = cut p (finish k) := by
    rw [front,← eq,← d.path.edge]
    rfl
  have b : Frame T P k E y p := ⟨d.path,r,t⟩
  refine ⟨_,b.complete d.strategy d.early ?_⟩
  intro n l w
  have j := ll (le_of_lt (later _)) l
  by_cases m : Turn False n
  · have u := d.via b l w m (by
      dsimp only [route]
      rw [ite_eq_right (no _),ite_eq_right (out _ j),d.path.depth_eq,
        ite_eq_right (ne_of_lt (tll (later k) l)).symm,d.path.1.cut_cut (down _) j])
    refine ⟨?_,fun _ => u⟩
    rw [d.path.edge,u]
    exact (b.own d.strategy l w m).2.1
  exact ⟨preserve_true succ.1 (r.1.length (refl _)) d.path t l m (b.member l w)
      (d.guard o a (ll j (le_of_lt (next _)))),fun r => (m r).elim⟩

theorem global_lift (ac : Brief824.Relative.choice M.toSets) (o : Zero.Ordered T L) (j : Index T P k K)
    (v : Strategy (arena c k) False s) (u : Path T p)
    (b : Follows M False (whole (arena c k) T False
      (Zero.table (arena c k) T False (action c k L K)) s) p) :
    ∃ y, Zero.Lifts c k False s p y := by
  have d : Adheres c k L K s p := ⟨v,u,Zero.responds (causal o c k K) ac v u b⟩
  by_cases a : Hits M (target c k s) p
  · exact d.lock j a
  exact d.safe o a

end IU8111DC.TreeGame.Challenge.One
