import R8111Play

/-! The internal subtree of histories whose every prefix stays outside the stabilized region. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Reachability
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {a b c d : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {r : Prop} {B L H R X Y G Q F f g h p s x y z α β : M.obj} {n m k : N M}


def Safe (T : Tree M) (X f : M.obj) :=
  ∀ i : N M, i ≤ depth T f → ¬M.mem (cut f i) X

theorem safeD (T : Tree M) (X : M.obj) (v : V C a) : D C (fun t => Safe T X (a t)) := by
  apply D.allN
  let i := Num.norm (V.last C)
  exact (i.le (depthD T v.up)).imp ((cutD v.up i).mem (V.const X)).neg

def shelter (T : Tree M) (X : M.obj) := Chart.part M T.nodes (Safe T X)

theorem shelter_iff (T : Tree M) (X f : M.obj) :
    M.mem f (shelter T X) ↔ M.mem f T.nodes ∧ Safe T X f :=
  Chart.part_spec (safeD T X (V.root M)) f

theorem Safe.out (a : Safe T X f) (v : M.mem f T.nodes) : ¬M.mem f X := by
  have b := a _ (refl _)
  rwa [(finite_node (T:=T) v).cut_self] at b

theorem Safe.restrict (a : Safe T X f) (v : M.mem f T.nodes) (l : n ≤ depth T f) :
    Safe T X (cut f n) := by
  intro i t
  rw [Challenge.dcut v l] at t
  rw [(finite_node (T:=T) v).cut_cut (sub_of_le l) t]
  exact a i (ll t l)

theorem Safe.extend (a : Safe T X f) (v : M.mem f T.nodes) (t : OptionAt T f x)
    (l : ¬M.mem (child T f x) X) : M.mem (child T f x) (shelter T X) := by
  refine (shelter_iff _ _ _).mpr ⟨t.2,fun i h => ?_⟩
  have w := finite_node (T:=T) v
  have b := w.snoc_map t.1
  have k : depth T (child T f x) = S (depth T f) := b.length
  rw [k] at h
  rcases h with h|h
  · rw [h,child,b.cut_self]; exact l
  have m := ltS.mp h
  rw [child,← b.cut_cut (sub_of_le (le_of_lt (next (depth T f)))) m,w.drop_snoc t.1]
  exact a i m

theorem Stable.all_out (d : Stable T H r B F X G) (v : M.mem f T.nodes)
    (u : ¬M.mem f X) (w : Turn r (depth T f)) (t : OptionAt T f x) :
    ¬M.mem (child T f x) X := fun h => u (d.closed v (.inl ⟨w,x,t,h⟩))

theorem Stable.some_out (d : Stable T H r B F X G) (v : M.mem f T.nodes)
    (u : ¬M.mem f X) : ∃ x, OptionAt T f x ∧ ¬M.mem (child T f x) X := by
  by_cases w : Turn r (depth T f)
  · obtain ⟨x,t⟩ := T.pruned _ v
    exact ⟨x,t,d.all_out v u w t⟩
  apply not_not.mp
  intro bad
  exact u (d.closed v (.inr ⟨w,fun x t => not_not.mp fun h => bad ⟨x,t,h⟩⟩))

structure Defense (T : Tree M) (H : M.obj) (r : Prop) (X Q : M.obj) : Prop where
  pruned : Challenge.Pruned T Q
  exact_set : ∀ f, M.mem f Q ↔ M.mem f T.nodes ∧ Safe T X f
  all_moves : ∀ f, M.mem f Q → Turn r (depth T f) →
    ∀ x, OptionAt T f x → M.mem (child T f x) Q
  avoids : ∀ p, Challenge.Body T Q p → ¬Hits M H p

theorem Stable.outside (d : Stable T H r B F X G) (sub : M.sub H T.nodes)
    (u : ¬M.mem M.empty X) : Defense T H r X (shelter T X) := by
  have subnode (f) (h : M.mem f (shelter T X)) := (shelter_iff _ _ _).mp h
  refine ⟨⟨fun f h => (subnode f h).1,?_,?_,?_⟩,shelter_iff T X,?_,?_⟩
  · refine (shelter_iff _ _ _).mpr ⟨T.root,fun i l => ?_⟩
    have e : depth T M.empty = 0 := (root_map M T.alphabet).length
    rw [e] at l
    rw [anti l (zle _),Challenge.cut_zero]
    exact u
  · intro f h n l
    obtain ⟨v,a⟩ := subnode _ h
    exact (shelter_iff _ _ _).mpr ⟨T.closed _ v n l,a.restrict v l⟩
  · intro f h
    obtain ⟨v,a⟩ := subnode _ h
    obtain ⟨x,t,b⟩ := d.some_out v (a.out v)
    exact ⟨x,t.1,a.extend v t b⟩
  · intro f h w x t
    obtain ⟨v,a⟩ := subnode _ h
    exact a.extend v t (d.all_out v (a.out v) w t)
  intro p h e
  obtain ⟨n,t⟩ := e
  obtain ⟨v,a⟩ := subnode _ (h.2 n)
  exact a.out v (d.hit sub _ t)

end IU8111DC.TreeGame.Reachability
