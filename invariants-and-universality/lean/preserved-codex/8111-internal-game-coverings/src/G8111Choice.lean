import G8111Outcome

/-! An ordinal indexing of the alphabet gives a legal move at every node, including in the actual relative model. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {C : Ctx M Γ}
variable {a b c d : Γ → M.obj} {i j : Γ → N M}
variable {A B X Y Z f g h p s x y : M.obj} {n m k : N M}
variable {T U R : Tree M} {r : Prop} {q t : M.obj}


variable {G α : M.obj}

def OptionAt (T : Tree M) (f x : M.obj) :=
  M.mem x T.alphabet ∧ M.mem (snoc f (depth T f) x) T.nodes

theorem optionD (T : Tree M) (v : V C a) (w : V C b) :
    D C (fun z => OptionAt T (a z) (b z)) :=
  (w.mem (V.const _)).and ((snocD v (depthD T v) w).mem (V.const _))

def LeastOption (T : Tree M) (G f x : M.obj) :=
  OptionAt T f x ∧ ∀ y, OptionAt T f y → ¬ M.mem (read M G y) (read M G x)

theorem leastD (T : Tree M) (G : M.obj) (v : V C a) (w : V C b) :
    D C (fun z => LeastOption T G (a z) (b z)) := by
  apply D.and (optionD T v w)
  apply D.all
  exact (optionD T v.up (V.last _)).imp
    ((((V.const G).rd (V.last _)).mem ((V.const G).rd w.up)).neg)

def select (T : Tree M) (G f : M.obj) := pick M.empty (LeastOption T G f)

theorem selectD (T : Tree M) (G : M.obj) (v : V C a) :
    V C (fun z => select T G (a z)) :=
  V.pick (r:=fun z => LeastOption T G (a z)) (V.const _) (leastD T G v.up (V.last _))

theorem map_read (l : M.Map G A B) (u : M.mem x A) :
    read M G x = M.app G x := by
  apply pick_spec (p:=M.atPair G x) (l.2 x u).2
  intro y z
  obtain ⟨w,_,a⟩ := l.1 _ z
  obtain ⟨rfl,h⟩ := op_inj (M:=M) a
  exact h

theorem select_spec (o : M.Ordinal α) (l : M.Map G T.alphabet α)
    (j : M.InjOn G T.alphabet) (h : M.mem f T.nodes) :
    LeastOption T G f (select T G f) := by
  obtain ⟨D,b⟩ := sep T.alphabet (optionD T (V.const f) (V.root M))
  have e (x) : M.mem x D ↔ OptionAt T f x :=
    (b x).trans ⟨And.right,fun a => ⟨a.1,a⟩⟩
  obtain ⟨R,k⟩ := replace D ((V.const G).rd (V.root M))
  obtain ⟨x,a⟩ := T.pruned f h
  have u := (k _).mpr ⟨x,(e x).mpr a,rfl⟩
  obtain ⟨w,v,d⟩ := M.foundation R (fun g => M.empty_spec _ (g ▸ u))
  obtain ⟨z,q,rfl⟩ := (k w).mp v
  have c := (e z).mp q
  have y : LeastOption T G f z :=
    ⟨c,fun t s p => d _ p ((k _).mpr ⟨_,(e t).mpr s,rfl⟩)⟩
  have unique (t) (a : LeastOption T G f t) : t = z := by
    have r (x) (m : M.mem x T.alphabet) : M.mem (read M G x) α := by
      rw [map_read l m]; exact (l.2 _ m).1
    rcases o.2.2 _ _ (r t a.1.1) (r z c.1) with p|p|p
    · rw [map_read l a.1.1,map_read l c.1] at p
      exact j _ _ a.1.1 c.1 p
    · exact (y.2 t a.1 p).elim
    exact (a.2 z c p).elim
  rw [select,pick_spec y unique]
  exact y

theorem strategies_exist (T : Tree M) (ac : Brief824.Relative.choice M.toSets)
    (r : Prop) : ∃ s, Strategy T r s := by
  obtain ⟨α,o,G,l,j,_⟩ := ac T.alphabet
  have e := draw_spec (turns T r M.omega) (selectD T G (V.root M))
  have k (f) (h : M.mem f (turns T r M.omega)) : OptionAt T f (select T G f) :=
    (select_spec (T:=T) o l j ((turns_iff _ _ _ _).mp h).1).1
  refine ⟨_,e.maps (fun f h => (k f h).1),fun f h => ?_⟩
  rw [e.get h]
  exact (k _ h).2

theorem relative_strategies (z : Real M) (T : Tree (Packed.relative z)) (r : Prop) :
    ∃ s, Strategy T r s := strategies_exist T (Packed.origin z).zfc.2 r

theorem relative_path (z : Real M) (T : Tree (Packed.relative z)) :
    ∃ p, Path T p := by
  obtain ⟨_,l⟩ := relative_strategies z T True
  obtain ⟨_,d⟩ := relative_strategies z T False
  exact ⟨_,(outcome_play l d).1⟩

theorem strategy_alphabet (v : Strategy T r s) :
    ∃ U : Tree M, U.alphabet = stock T r M.omega ∧
      ∀ f, Strategy T r f ↔ M.mem (snoc M.empty (0 : N M) f) U.nodes := by
  refine ⟨full M (stock T r M.omega) ⟨s,(stock_iff _ _ _ _).mpr v⟩,rfl,fun f => ?_⟩
  constructor
  · intro h
    exact (words_iff _ _ _).mpr ⟨_,(root_map M _).snoc_map ((stock_iff _ _ _ _).mpr h)⟩
  intro h
  obtain ⟨n,e⟩ := (words_iff M (stock T r M.omega) _).mp h
  have l : M.mem (0 : N M).v n.v := by
    have k : Maps M (S (0 : N M)).v (M.pair f f) (snoc M.empty (0 : N M) f) :=
      (root_map M _).snoc_map ((M.pair_spec _ _ _).mpr (.inl rfl))
    exact k.domSub e _ (next (0 : N M))
  have b := e.2 _ l
  rw [snoc_last] at b
  exact (stock_iff _ _ _ _).mp b

end IU8111DC.TreeGame
