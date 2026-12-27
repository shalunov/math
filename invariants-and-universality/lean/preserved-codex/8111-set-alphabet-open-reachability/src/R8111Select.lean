import R8111Stable

/-! Legal least descending moves, with the least legal move off the unhit region. Only the alphabet needs a well-order. -/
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


def Eligible (T : Tree M) (H X G f x : M.obj) :=
  OptionAt T f x ∧ (M.mem f X → ¬M.mem f H → Lower M X G f (child T f x))

theorem eligibleD (T : Tree M) (H X G : M.obj) (v : V C a) (w : V C b) :
    D C (fun z => Eligible T H X G (a z) (b z)) :=
  let y := childD T v w
  (optionD T v w).and ((v.mem (V.const X)).imp ((v.mem (V.const H)).neg.imp
    ((y.mem (V.const X)).and (((V.const G).rd y).mem ((V.const G).rd v)))))

theorem Stable.available (d : Stable T H r B F X G) (v : M.mem f T.nodes)
    (u : Turn r (depth T f)) : ∃ x, Eligible T H X G f x := by
  by_cases h : M.mem f X ∧ ¬M.mem f H
  · obtain ⟨_,x,e,k⟩ := (d.lower h.1 h.2).resolve_right (fun t => t.1 u)
    exact ⟨x,e,fun _ _ => k⟩
  obtain ⟨x,e⟩ := T.pruned _ v
  exact ⟨x,e,fun a b => (h ⟨a,b⟩).elim⟩

def Least (T : Tree M) (H X G L f x : M.obj) :=
  Eligible T H X G f x ∧
    ∀ y, Eligible T H X G f y → ¬ M.mem (read M L y) (read M L x)

theorem leastD (T : Tree M) (H X G L : M.obj) (v : V C a) (w : V C b) :
    D C (fun z => Least T H X G L (a z) (b z)) := by
  apply D.and (eligibleD T H X G v w)
  apply D.all
  exact (eligibleD T H X G v.up (V.last _)).imp
    ((((V.const L).rd (V.last _)).mem ((V.const L).rd w.up)).neg)

def move (T : Tree M) (H X G L f : M.obj) := pick M.empty (Least T H X G L f)

theorem moveD (T : Tree M) (H X G L : M.obj) (v : V C a) :
    V C (fun z => move T H X G L (a z)) :=
  V.pick (r:=fun z => Least T H X G L (a z)) (V.const _) (leastD T H X G L v.up (V.last _))

theorem move_spec (o : M.Ordinal α) (l : M.Map L T.alphabet α)
    (j : M.InjOn L T.alphabet) (a : ∃ x, Eligible T H X G f x) :
    Least T H X G L f (move T H X G L f) := by
  obtain ⟨D,b⟩ := sep T.alphabet (eligibleD T H X G (V.const f) (V.root M))
  have e (x) : M.mem x D ↔ Eligible T H X G f x :=
    (b x).trans ⟨And.right,fun h => ⟨h.1.1,h⟩⟩
  obtain ⟨R,k⟩ := replace D ((V.const L).rd (V.root M))
  obtain ⟨x,t⟩ := a
  have u := (k _).mpr ⟨x,(e x).mpr t,rfl⟩
  obtain ⟨w,v,d⟩ := M.foundation R (fun h => M.empty_spec _ (h ▸ u))
  obtain ⟨z,q,rfl⟩ := (k w).mp v
  have c := (e z).mp q
  have y : Least T H X G L f z :=
    ⟨c,fun t s p => d _ p ((k _).mpr ⟨_,(e t).mpr s,rfl⟩)⟩
  have unique (t) (a : Least T H X G L f t) : t = z := by
    have key (x) (m : M.mem x T.alphabet) : M.mem (read M L x) α := by
      rw [map_read l m]; exact (l.2 _ m).1
    rcases o.2.2 _ _ (key t a.1.1.1) (key z c.1.1) with p|p|p
    · rw [map_read l a.1.1.1,map_read l c.1.1] at p
      exact j _ _ a.1.1.1 c.1.1 p
    · exact (y.2 t a.1 p).elim
    exact (a.2 z c p).elim
  rw [move,pick_spec y unique]
  exact y

structure Descending (T : Tree M) (H : M.obj) (r : Prop) (X G s : M.obj) : Prop where
  legal : Strategy T r s
  order : ∃ α L, M.Ordinal α ∧ M.Map L T.alphabet α ∧ M.InjOn L T.alphabet ∧
    ∀ f, M.mem f (turns T r M.omega) → Least T H X G L f (read M s f)

theorem Stable.strategy (d : Stable T H r B F X G) (ac : Brief824.Relative.choice M.toSets) :
    ∃ s, Descending T H r X G s := by
  obtain ⟨α,o,L,l,j,_⟩ := ac T.alphabet
  have e := draw_spec (turns T r M.omega) (moveD T H X G L (V.root M))
  have k (f) (h : M.mem f (turns T r M.omega)) :
      Least T H X G L f (move T H X G L f) := by
    obtain ⟨a,b,_⟩ := (turns_iff _ _ _ _).mp h
    exact move_spec o l j (d.available a b)
  refine ⟨_,⟨e.maps (fun f h => (k f h).1.1.1),fun f h => ?_⟩,α,L,o,l,j,fun f h => ?_⟩
  · rw [e.get h]; exact (k _ h).1.1.2
  rw [e.get h]; exact k _ h

theorem Descending.at_turn (d : Descending T H r X G s) (v : M.mem f (turns T r M.omega)) :
    Eligible T H X G f (read M s f) := by
  obtain ⟨_,_,_,_,_,l⟩ := d.order
  exact (l _ v).1

end IU8111DC.TreeGame.Reachability
