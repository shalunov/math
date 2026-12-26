import CECompress
open IU16410 IU823FO Classical
noncomputable section
namespace CE321
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

def patterns (M : Model.{u}) (n m : M.obj) :=
  M.power (prod M (M.power n) (M.power m))
theorem patterns_finite (n m : N M) : Small M (patterns M n.v m.v) :=
  ((nsmall n).power.product (nsmall m).power).power
theorem valid_pattern (n m : N M) (w v : M.obj) :
    M.mem (joint M n.v m.v w v) (patterns M n.v m.v) := by
  have p := joint_link n m w v
  apply (M.power_spec _ _).mpr
  apply p.mono
  intro x y h
  exact (at_prod _ _ _ _).mpr ⟨(actual n w).bounds _ (p.at h).1,(actual m v).bounds _ (p.at h).2⟩

def value (M : Model.{u}) (u F i j R t : M.obj) :=
  if read M (read M F i) (unpack M (ar M u i).v R M.empty t) =
    read M (read M F j) (unpack M (ar M u j).v R M.one t) then M.one else M.empty
def sheets (M : Model.{u}) (u F i j : M.obj) :=
  graph M (patterns M (ar M u i).v (ar M u j).v) fun R =>
    graph M (tuples M (slots M (ar M u i).v (ar M u j).v R)) (value M u F i j R)
def colors (M : Model.{u}) (T u F : M.obj) :=
  graph M T fun i => graph M T (sheets M u F i)
def observe (M : Model.{u}) (c i j R t : M.obj) :=
  read M (read M (read M (read M c i) j) R) t

theorem dunpack (p : V A f) (q : V A g) (r : V A h) (s : V A k) :
    V A (fun z => unpack M (f z) (g z) (h z) (k z)) := by unfold unpack; pf
theorem dvalue (u F : M.obj) (p : V A f) (q : V A g) (r : V A h) (s : V A k) :
    V A (fun z => value M u F (f z) (g z) (h z) (k z)) := by
  unfold value ar; repeat' first | pstep | with_reducible apply dunpack
theorem dsheets (u F : M.obj) (p : V A f) (q : V A g) :
    V A (fun z => sheets M u F (f z) (g z)) := by
  unfold sheets patterns
  apply dgraph
  · unfold ar; pf
  apply dgraph
  · unfold ar; pf
  apply dvalue <;> pf

variable {T u F i j e R t w v : M.obj}
theorem observe_color (hi : M.mem i T) (hj : M.mem j T)
    (hR : M.mem R (patterns M (ar M u i).v (ar M u j).v))
    (ht : Tuple M (slots M (ar M u i).v (ar M u j).v R) t) :
    observe M (colors M T u F) i j R t = value M u F i j R t := by
  have d : V (base M) (fun i => graph M T (sheets M u F i)) := by
    apply dgraph; · pf
    apply dsheets <;> pf
  have k : V (base M) (fun R => graph M (tuples M (slots M (ar M u i).v (ar M u j).v R))
      (value M u F i j R)) := by
    apply dgraph; · pf
    apply dvalue <;> pf
  rw [observe,colors,read_graph d hi,read_graph (p:=sheets M u F i)
    (dsheets _ _ (V.const _) (V.root _)) hj,sheets,read_graph k hR,
    read_graph (p:=value M u F i j R)
      (dvalue _ _ (V.const _) (V.const _) (V.const _) (V.root _)) ((mem_tuples _ _).mpr ht)]

def BooleanFamily (M : Model.{u}) (T u c : M.obj) :=
  ∀ i j, M.mem i T → M.mem j T → ∀ R,
    M.mem R (patterns M (ar M u i).v (ar M u j).v) →
    ∀ t, Tuple M (slots M (ar M u i).v (ar M u j).v R) t →
    observe M c i j R t = M.empty ∨ observe M c i j R t = M.one

theorem two_colors (T u F : M.obj) : BooleanFamily M T u (colors M T u F) := by
  intro i j hi hj R hR t ht
  rw [observe_color hi hj hR ht,value]
  split
  · exact .inr rfl
  · exact .inl rfl

/-- Ordinal projection on distinct inputs only. The finite sheet index R
is internal and does not require enumerating any family of answer sets. -/
def ConstantOnShapes (M : Model.{u}) (T u c e : M.obj) :=
  ∀ i j, M.mem i T → M.mem j T → ∀ R,
    M.mem R (patterns M (ar M u i).v (ar M u j).v) →
    let D := slots M (ar M u i).v (ar M u j).v R
    ∀ t t', Tuple M D t → Tuple M D t' → Distinct M D t → Distinct M D t' →
      shape M D t = shape M D t' →
      observe M c i j R (liftTuple M e D t) = observe M c i j R (liftTuple M e D t')

theorem lift_read (e n w : M.obj) (h : M.mem i n) :
    read M (liftTuple M e n w) i = read M e (read M w i) := read_graph (by pf) h
theorem lift_full (maps : ∀ a, Listed M a → Listed M (read M e a) ∧ Endless M (read M e a))
    (n w : M.obj) (h : Tuple M n w) : Full M n (liftTuple M e n w) := by
  refine ⟨⟨graph_canon _ (by pf),?_⟩,?_⟩
  · intro i hi; rw [lift_read _ _ _ hi]; exact (maps _ (h.2 _ hi)).1
  · intro i hi; rw [lift_read _ _ _ hi]; exact (maps _ (h.2 _ hi)).2

theorem test_true (hi : M.mem i T) (hj : M.mem j T)
    (maps : ∀ a, Listed M a → Listed M (read M e a) ∧ Endless M (read M e a))
    (p : Tuple M (ar M u i).v w) (q : Tuple M (ar M u j).v v)
    (h : R = joint M (ar M u i).v (ar M u j).v w v) :
    let n := (ar M u i).v
    let m := (ar M u j).v
    observe M (colors M T u F) i j R
      (liftTuple M e (slots M n m R) (compact M n m R w v)) = M.one ↔
    agrees M e (read M F i) (read M F j) n m w v := by
  have ha := (compact_valid _ _ p q h).1
  have hr := valid_pattern (ar M u i) (ar M u j) w v
  rw [← h] at hr
  have k := unpack_both _ _ p q h e
  dsimp only
  rw [observe_color hi hj hr (lift_full maps _ _ ha).1,value,k.1,k.2]
  unfold agrees ans
  split
  next d => exact iff_of_true rfl d
  next d => exact iff_of_false (Ne.symm (one_ne M)) d

theorem mixed (maps : ∀ a, Listed M a → Listed M (read M e a) ∧ Endless M (read M e a))
    (same : ConstantOnShapes M T u (colors M T u F) e) : Coherent M T u e F := by
  intro i j hi hj w v w' v' p q p' q' h
  let n := ar M u i
  let m := ar M u j
  let R := joint M n.v m.v w v
  have a := compact_valid n m p q (R:=R) rfl
  have b := compact_valid n m p' q' h
  have sh := compact_shape n m p q p' q' rfl h
  have g := same i j hi hj R (valid_pattern n m w v) _ _ a.1 b.1 a.2 b.2 sh
  exact (test_true (F:=F) hi hj maps p q (R:=R) rfl).symm.trans
    ((iff_of_eq (congrArg (fun x => x = M.one) g)).trans
      (test_true hi hj maps p' q' h))
end CE321
