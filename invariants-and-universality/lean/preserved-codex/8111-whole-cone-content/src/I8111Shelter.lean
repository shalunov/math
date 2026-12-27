import I8111Aux

/-! A legal announcement for the defensive branch, computed on the full tree, with all False moves preserved after its odd stem. -/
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


def guardTree (T : Tree M) (k : N M) (H f : M.obj) :=
  Positive.defense T k T.nodes f (zone T H)

theorem guardD (T : Tree M) (k : N M) (a : V C u) (b : V C v) :
    V C (fun i => guardTree T k (u i) (v i)) :=
  partD (P:=fun i => Positive.Clear T k (zone T (u i))) (resD T (V.const _) b)
    (Zero.varClear T k (zoneD T a).up (V.last _))

theorem guard_second (a : M.mem f T.nodes) (b : depth T f = reply k) (e : ¬M.mem f (zone T H))
    (r : Below T g f) :
    Second T f (residual T T.nodes g) (guardTree T k H f) := by
  obtain ⟨_,_,d⟩ := stable T H
  have m : M.mem f (guardTree T k H f) := by
    apply (Positive.defense_iff _ _ _ _ _ _).mpr
    refine ⟨res_self a (full_pruned T),fun i h j => ?_⟩
    rw [anti j (by rwa [b]),(finite_node (T:=T) a).cut_self]
    exact e
  have sub : M.sub (guardTree T k H f) (residual T T.nodes f) :=
    fun _ t => ((Positive.defense_iff _ _ _ _ _ _).mp t).1
  have v := (full_pruned T).res a
  have cl (y) (t : M.mem y (guardTree T k H f)) (n : N M) (h : n ≤ depth T y) :
      M.mem (cut y n) (guardTree T k H f) :=
    (Positive.defense_iff _ _ _ _ _ _).mpr ⟨v.closed _ (sub _ t) _ h,
      ((Positive.defense_iff _ _ _ _ _ _).mp t).2.initial (v.sub _ (sub _ t)) h⟩
  have step (y) (t : M.mem y (guardTree T k H f)) (l : Below T f y)
      (x) (z : OptionAt T y x) (j : ¬M.mem (snoc y (depth T y) x) (zone T H)) :
      M.mem (snoc y (depth T y) x) (guardTree T k H f) :=
    (Positive.defense_iff _ _ _ _ _ _).mpr
      ⟨(residual_move (full_pruned T) (sub _ t) l z.1).mpr z.2,
        ((Positive.defense_iff _ _ _ _ _ _).mp t).2.extend (v.sub _ (sub _ t)) z.1 j⟩
  have out (y) (t : M.mem y (guardTree T k H f)) (l : depth T f ≤ depth T y) :
      ¬M.mem y (zone T H) :=
    ((Positive.defense_iff _ _ _ _ _ _).mp t).2.out (v.sub _ (sub _ t)) (by rwa [← b])
  refine ⟨⟨fun _ t => v.sub _ (sub _ t),?_,cl,?_⟩,m,?_,?_⟩
  · have j := cl _ m _ (zle _)
    rwa [cut_zero] at j
  · intro y t
    rcases split_lt (depth T y) (depth T f) with l|l
    · have p := finite_node (T:=T) a
      have j := p.split (sub_of_le (Sle.mpr l))
      rw [forced_prefix (full_pruned T) (sub _ t) (le_of_lt l)] at j
      exact ⟨_,p.2 _ l,j ▸ cl _ m _ (Sle.mpr l)⟩
    have w := v.sub _ (sub _ t)
    have p : Below T f y := ((mem_res _ _ _ _).mp (sub _ t)).2.elim id
      (fun x => common (Challenge.same a) x a l)
    obtain ⟨x,q,h⟩ := d.some_out w (out _ t l)
    exact ⟨x,q.1,step y t p x q h⟩
  · rw [res_nested (fun _ h => h) a r]
    exact sub
  intro y t l i eq turn x w j
  have tr := local_turn (depth T f) i
  rw [Fixed.first_false b,← eq] at tr
  have opt : OptionAt T y x := ⟨w,res_sub _ _ _ _ j⟩
  exact step y t l x opt (d.all_out (v.sub _ (sub _ t)) (out _ t l.1) (tr.mpr turn) opt)

theorem no_goal_in_guard (v : M.mem h (guardTree T k H f)) (l : reply k ≤ depth T h)
    (sub : M.sub H T.nodes) : ¬M.mem h H := by
  obtain ⟨_,_,d⟩ := stable T H
  obtain ⟨m,q⟩ := (Positive.defense_iff _ _ _ _ _ _).mp v
  exact fun h => q.out (res_sub _ _ _ _ m) l (d.hit sub _ h)

end IU8111DC.TreeGame.Challenge.One
