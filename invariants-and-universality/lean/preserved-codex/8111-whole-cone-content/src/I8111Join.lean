import I8111Answer

/-! Internal union over the original play with a fixed first answer. All later labels are forced. -/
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


def row (T : Tree M) (k : N M) (y p x : M.obj) :=
  if M.mem x (finish k).v then read M y x
  else M.ordered (read M p x) (residual T (carried T y (finish k)) (cut p (S (asN M x))))

def weave (T : Tree M) (k : N M) (y p : M.obj) := draw M M.omega (row T k y p)
def resume (T : Tree M) (k : N M) (y h : M.obj) := draw M (depth T h).v (row T k y h)

theorem labelD (T : Tree M) (k : N M) (a : V C u) (b : V C v) (x : V C d) :
    V C (fun i => row T k (u i) (v i) (d i)) :=
  V.ite (x.mem (V.const _)) (a.rd x)
    ((b.rd x).ord (resD T (carriedD T a (Num.const _)) (cutD b (Num.norm x).s)))

theorem resumeD (T : Tree M) (k : N M) (a : V C u) (b : V C v) :
    V C (fun i => resume T k (u i) (v i)) :=
  drawD (F:=fun i => row T k (u i) (v i)) (depthD T b).v (labelD T k a.up b.up (V.last _))

theorem weave_exact (T : Tree M) (k : N M) (y p : M.obj) :
    Exact M M.omega (row T k y p) (weave T k y p) :=
  draw_spec _ (labelD T k (V.const y) (V.const p) (V.root M))

structure Frame (T : Tree M) (P : M.obj) (k : N M) (E y p : M.obj) : Prop where
  path : Path T p
  replyAt : Response T P k E y
  front : plain y (finish k) = cut p (finish k)

theorem Frame.maps (b : Frame T P k E y p) :
    Maps M M.omega (alphabet T) (weave T k y p) := by
  apply (weave_exact _ _ _ _).maps
  intro x a
  unfold row
  split
  · exact b.replyAt.1.1.2 _ ‹_›
  exact pair_letter (b.path.1.2 _ a)
    (fun _ u => (b.replyAt.1.state (refl _)).1.sub _ (res_sub _ _ _ _ u))

theorem Frame.truncate (b : Frame T P k E y p) (n : N M) :
    resume T k y (cut p n) = cut (weave T k y p) n := by
  have d := draw_spec n.v (labelD T k (V.const y) (V.const (cut p n)) (V.root M))
  have eq (x) (a : M.mem x n.v) :
      row T k y (cut p n) x = row T k y p x := by
    let i : N M := ⟨x,down n x a⟩
    change row T k y (cut p n) i.v = row T k y p i.v
    rw [row,row,cut_get p (show i < n from a),asN_v,b.path.1.cut_cut (down n) (Sle.mpr a)]
  rw [resume,b.path.depth_eq]
  have m := d.maps (Y:=alphabet T) (fun x a => by
    rw [eq x a,← (weave_exact T k y p).get (down n x a)]
    exact b.maps.2 _ (down n x a))
  apply m.ext (b.maps.clip (down n))
  intro x t
  rw [d.get t,eq _ t,clip_get _ t,(weave_exact _ _ _ _).get (down n _ t)]

theorem Frame.short (b : Frame T P k E y p) : cut (weave T k y p) (finish k) = y := by
  apply (b.maps.clip (down _)).ext b.replyAt.1.1
  intro x t
  rw [clip_get _ t,(weave_exact _ _ _ _).get (down _ _ t),row,ite_eq_left t]

theorem Frame.carry (b : Frame T P k E y p) (l : finish k ≤ n) :
    carried T (cut (weave T k y p) n) (finish k) = carried T y (finish k) := by
  refine agree_carried (n:=finish k) ?_ T (refl _)
  intro i j
  rw [cut_get _ (tll j l),← cut_get (weave T k y p) j,b.short]

theorem Frame.view (b : Frame T P k E y p) (n : N M) :
    plain (cut (weave T k y p) n) n = cut p n := by
  apply (plain_map (b.maps.clip (down n)) (sub_of_le (refl n))).extN (b.path.1.clip (down _))
  intro i a
  rw [plain_get _ a,clip_get _ a,clip_get _ a,(weave_exact _ _ _ _).get i.ok,row]
  split
  next j =>
    rw [← plain_get y (show i < finish k from j),b.front,cut_get _ (show i < finish k from j)]
  rw [fst_pair]

theorem Frame.letter (_b : Frame T P k E y p) (l : finish k ≤ n) :
    read M (weave T k y p) n.v =
      M.ordered (read M p n.v) (residual T (carried T y (finish k)) (cut p (S n))) := by
  rw [(weave_exact _ _ _ _).get n.ok,row,ite_eq_right (show ¬ M.mem n.v (finish k).v from nlt l),asN_v]

end IU8111DC.TreeGame.Challenge.One
