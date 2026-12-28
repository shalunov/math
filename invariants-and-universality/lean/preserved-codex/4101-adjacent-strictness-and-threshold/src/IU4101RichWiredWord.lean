import IU4101RichFiniteAbs
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101Rich
open IU16410 IU823FO IU4101ChartLift IU4101Chart IU4101LimitLocation
open IU4101InternalCollapse IU4102.Native IU4103 IU4101ADRecoding IU4101FrozenAncestors
open IU4101DictionaryInitial IU4101ActualRelative IU222FO.ActualRelative IU4101Fusion
attribute [local instance] IU4101Fusion.instMem
universe u
variable {M K : Model.{u}}
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000


theorem branch_prefix {A : WiringData M} {t f i : M.obj} {n k : N M}
    (tm : maps t (S n).v M.omega) (fm : maps f M.omega M.omega) (pt : past f (S n).v t) :
    Branch A i t n k ↔ Branch A i f n k := by
  have eq := IU4101Dictionary.tab_same (fnVal M t) (fnVal M f) (S n) (by
    intro m lt
    unfold IU823FO.val
    exact congrArg (asN M) (read_old tm ((valPast pt).mpr ⟨lt,legal_read_old fm m.ok⟩)))
  unfold Branch
  rw [eq]

theorem extend_word {t : M.obj} {n : N M}
    (tm : maps t (S n).v M.omega) : ∃ f, maps f M.omega M.omega ∧ past f (S n).v t := by
  obtain ⟨f,g⟩ := fnVal M t
  have fm : maps f M.omega M.omega := (numeric_play_iff f).mpr (g.fun_eq.symm ▸ g)
  have eq : word f n = t := by
    rw [prefix_number fm,g.fun_eq]
    exact history_round_trip (n := S n) tm
  exact ⟨f,fm,eq ▸ word_past f n⟩

variable {s : Setting M} {p : Real M} {A : WiringData (inner p)} {a W : (inner p).obj}

structure Capture (s : Setting M) (p : Real M) (A : WiringData (inner p))
    (a W : (inner p).obj) : Prop where
  wired : Wired s p A
  height : (inclusion p).i a = s.P.a
  ord : IU4102.ord a
  ladder : IU4102.ladder (inner p).omega a A.L
  book : Book A a W

theorem Capture.space (c : Capture s p A a W) : SpacedLadders (inner p).omega a A.L := by
  apply spaced_down (inclusion p)
  rw [c.height,c.wired.ladder]
  exact s.trees.spaced

theorem Capture.rank {l : (inner p).obj} (c : Capture s p A a W) (la : l ∈ a) :
    (inclusion p).i l ∈ s.P.a :=
  c.height ▸ ((inclusion p).initial.mem l a).mpr la

theorem Capture.rel {l n r : (inner p).obj}
    (c : Capture s p A a W) (nr : IU4102.rel A.L l n r) :
    IU4102.rel s.L ((inclusion p).i l) ((inclusion p).i n) ((inclusion p).i r) :=
  c.wired.ladder ▸ ((inclusion p).initial.relAbs _ _ _ _).mpr nr

theorem Capture.outer_row {l r : (inner p).obj} {n : N (inner p)}
    (c : Capture s p A a W) (la : l ∈ a) (nr : IU4102.rel A.L l n.v r) :
    ∃ b, IU4102.val s.W ((inclusion p).i r) b ∧
      IU4102.graph b (fun u => maps u ((inclusion p).i (S n).v) M.omega)
        (IU4102.el M.omega) ∧ IU4101.onto b (IU4102.el M.omega) ∧ IU4101.inj b :=
  s.trees.words.slots _ _ _ _ (c.rank la) (c.rel nr)
    (((inclusion p).initial.succAbs _ _).mpr (original_succ n))

/-- The captured numerical branch table interpreted on a finite word
is the very same physical slot as in the outer diagram. -/
theorem Capture.branch_word {l r t : (inner p).obj} {n k : N (inner p)} {b : M.obj}
    (c : Capture s p A a W) (la : l ∈ a) (nr : IU4102.rel A.L l n.v r)
    (rb : IU4102.val s.W ((inclusion p).i r) b) (tm : maps t (S n).v (inner p).omega) :
    Branch A l t n k ↔ IU4102.val b ((inclusion p).i t) ((inclusion p).i k.v) := by
  let J := inclusion p
  obtain ⟨f,fm,pt⟩ := extend_word tm
  have fm' := numeric_up J fm
  rw [J.omega] at fm'
  have tw : word (J.i f) (J.number n) = J.i t :=
    word_exact s.P.H ⟨J.i (S n).v,(J.number (S n)).ok,
      (J.initial.succAbs _ _).mpr (original_succ n),past_up J pt⟩
  have rungEq : rung s.L (J.i l) (J.number n) = J.i r :=
    rung_read s.trees.ladders (c.rel nr)
  obtain ⟨b',rb',bg,_,_⟩ := c.outer_row la nr
  have be := s.trees.words.distinct _ _ _ rb' rb
  subst b'
  have pos := numeric_up J tm
  have rk := legal_read_old bg pos
  let m : N M := ⟨_,(typed bg rk).2⟩
  rw [branch_prefix tm fm pt,branch_abs s c.wired (c.rank la) fm']
  unfold address
  rw [tw,rungEq,word_bank_read s.trees.words rb]
  change asN M m.v = J.number k ↔ _
  rw [asN_v]
  exact ⟨fun e => (show m.v = (inclusion p).i k.v from congrArg N.v e) ▸ (show IU4102.val b ((inclusion p).i t) m.v from rk),fun h => N.ext (unique bg rk h)⟩

end IU4101Rich
