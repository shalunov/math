import G8111Cover

/-! The unrestricted internal alphabet tree and interleaving bijection for the actual ordinary board. -/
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


def words (M : Model.{u}) (A : M.obj) :=
  Chart.part M (box M M.omega A) (fun h => ∃ n : N M, Maps M n.v A h)

theorem words_iff (M : Model.{u}) (A f : M.obj) :
    M.mem f (words M A) ↔ ∃ n : N M, Maps M n.v A f := by
  have d : D (base M) (fun h => ∃ n : N M, Maps M n.v A h) := by
    apply D.exN
    exact mapsD (Num.norm (V.last _)).v (V.const A) (V.root M).up
  rw [words,Chart.part_spec d]
  exact ⟨And.right,fun ⟨n,h⟩ => ⟨h.bound (down n),n,h⟩⟩

def full (M : Model.{u}) (A : M.obj) (v : ∃ x, M.mem x A) : Tree M where
  alphabet := A
  nodes := words M A
  finite := fun f => (words_iff M A f).mp
  root := (words_iff _ _ _).mpr ⟨_,root_map M A⟩
  closed := by
    intro f t n l
    obtain ⟨m,h⟩ := (words_iff _ _ _).mp t
    rw [h.length] at l
    exact (words_iff _ _ _).mpr ⟨n,h.clip (sub_of_le l)⟩
  pruned := by
    intro f t
    obtain ⟨m,h⟩ := (words_iff _ _ _).mp t
    obtain ⟨x,e⟩ := v
    rw [h.length]
    exact ⟨x,e,(words_iff _ _ _).mpr ⟨S m,h.snoc_map e⟩⟩

theorem full_path (v : ∃ x, M.mem x A) :
    Path (full M A v) f ↔ Maps M M.omega A f :=
  ⟨And.left,fun h => ⟨h,fun n => (words_iff _ _ _).mpr ⟨n,h.clip (down n)⟩⟩⟩

def ordinary (M : Model.{u}) := full M M.omega ⟨_,(0 : N M).ok⟩

theorem ordinary_path : Path (ordinary M) f ↔ Maps M M.omega M.omega f := full_path _

def firstSeq (M : Model.{u}) (f : M.obj) : Fn M := fun i => val M f (ev i)
def lastSeq (M : Model.{u}) (f : M.obj) : Fn M := fun i => val M f (S (ev i))

theorem firstD (v : V C a) : FnV C (fun t => firstSeq M (a t)) :=
  let m := Num.norm (V.last C)
  Num.val v.up (m.add m)

theorem lastD (v : V C a) : FnV C (fun t => lastSeq M (a t)) :=
  let m := Num.norm (V.last C)
  Num.val v.up (m.add m).s

def separate (M : Model.{u}) (f : M.obj) : Plays M :=
  (⟨firstSeq M f,(firstD (V.root M)).internal f⟩,
   ⟨lastSeq M f,(lastD (V.root M)).internal f⟩)

theorem separateD (v : V C a) : V C (fun t => addr (separate M (a t))) :=
  (firstD v).graph.ord (lastD v).graph

def digit (w : Plays M) (i : N M) :=
  if hi (div2 i) = 0 then w.1.val (lo (div2 i)) else w.2.val (lo (div2 i))

theorem digitD (w : Plays M) (v : Num C i) : Num C (fun t => digit w (i t)) :=
  let k := (FnV.fixed (compDiv (fun _ : N M => 0)).1).call v
  Num.cond (k.hi.eq (Num.const _)) ((FnV.fixed w.1.2).call k.lo) ((FnV.fixed w.2.2).call k.lo)

def weave (w : Plays M) := draw M M.omega (fun x => (digit w (asN M x)).v)

theorem weave_exact (w : Plays M) :
    Exact M M.omega (fun x => (digit w (asN M x)).v) (weave w) :=
  draw_spec _ (digitD w (Num.norm (V.root M))).v

theorem weave_path (w : Plays M) : Path (ordinary M) (weave w) :=
  ordinary_path.mpr ((weave_exact w).maps fun _ _ => N.ok _)

theorem weave_even (w : Plays M) (n : N M) :
    read M (weave w) (ev n).v = (w.1.val n).v := by
  rw [(weave_exact w).get (ev n).ok,asN_v]
  simp only [digit,div_even,hi_cp,lo_cp,ite_true]

theorem weave_odd (w : Plays M) (n : N M) :
    read M (weave w) (S (ev n)).v = (w.2.val n).v := by
  rw [(weave_exact w).get (S (ev n)).ok,asN_v]
  simp only [digit,div_odd,hi_cp,lo_cp,ite_eq_right nz]

theorem separate_weave (w : Plays M) : separate M (weave w) = w := by
  apply Prod.ext <;> apply Subtype.ext <;> funext n
  · change asN M (read M (weave w) (ev n).v) = _
    rw [weave_even,asN_v]
  change asN M (read M (weave w) (S (ev n)).v) = _
  rw [weave_odd,asN_v]

theorem as_num (e : M.mem x M.omega) : (asN M x).v = x :=
  congrArg N.v (asN_v (⟨x,e⟩ : N M))

theorem weave_at (f : M.obj) (n : N M) :
    read M (weave (separate M f)) n.v = (val M f n).v := by
  rcases parity n with ⟨i,rfl|rfl⟩
  · exact weave_even _ _
  exact weave_odd _ _

theorem weave_separate (e : Path (ordinary M) f) : weave (separate M f) = f :=
  (weave_path _).1.extOmega e.1 fun n =>
    (weave_at _ n).trans (as_num (e.1.2 _ n.ok))

theorem realize (e : M.mem f (ordinary M).nodes) :
    cut (weave (separate M f)) (depth (ordinary M) f) = f := by
  have d := finite_node (T:=ordinary M) e
  apply ((weave_path _).1.clip (down _)).extN d
  intro i l
  exact (cut_get _ l).trans ((weave_at f i).trans (as_num (d.2 _ l)))

def board (M : Model.{u}) (W : M.obj) :=
  Chart.part M (paths (ordinary M)) (fun p => M.mem (addr (separate M p)) W)

theorem board_iff (M : Model.{u}) (W p : M.obj) :
    M.mem p (board M W) ↔ Path (ordinary M) p ∧ WinSet M W (separate M p) := by
  rw [board,Chart.part_spec ((separateD (V.root M)).mem (V.const W)),paths_iff,Reach.addr_wins]

theorem board_at (W : M.obj) (w : Plays M) :
    M.mem (weave w) (board M W) ↔ WinSet M W w := by
  rw [board_iff,and_iff_right (weave_path w),separate_weave]

end IU8111DC.TreeGame
