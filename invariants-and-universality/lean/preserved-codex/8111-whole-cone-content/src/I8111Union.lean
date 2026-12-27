import I8111Chain

/-! Replacement on model omega forms the union of the coherent lifted words without external limits. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Zero
universe u
variable {M : Model.{u}}
open Classical Phase
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T : Tree M} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


def thread (M : Model.{u}) (U p : M.obj) (l : N M) :=
  draw M M.omega (fun x => read M (read M U (cut p (S (plus l (asN M x))))) x)

theorem thread_exact (M : Model.{u}) (U p : M.obj) (l : N M) :
    Exact M M.omega (fun x => read M (read M U (cut p (S (plus l (asN M x))))) x)
      (thread M U p l) :=
  let x := V.root M
  draw_spec _ (((V.const U).rd (cutD (V.const p) ((Num.const l).add (Num.norm x)).s)).rd x)

theorem Chain.map (r : Chain c k s z p U l) :
    Maps M M.omega (alphabet T) (thread M U p l) := by
  apply (thread_exact _ _ _ _).maps
  intro x a
  let i : N M := ⟨x,a⟩
  rw [show asN M x = i from asN_v i]
  exact (r.runs _ (ll (leP l i) (le_of_lt (next _)))).1.2 _ (Sle.mp (monoS (leQ l i)))

theorem Chain.cut_eq (r : Chain c k s z p U l) (e : l ≤ n) :
    cut (thread M U p l) n = read M U (cut p n) := by
  apply (r.map.clip (down n)).extN (r.runs n e).1
  intro i a
  rw [clip_get _ a,(thread_exact _ _ _ _).get i.ok,asN_v]
  rcases total n (S (plus l i)) with h|h
  · rw [← cut_get (read M U (cut p (S (plus l i)))) a,r.coherent _ _ e h]
  have b : i < S (plus l i) := Sle.mp (monoS (leQ l i))
  rw [← cut_get (read M U (cut p n)) b,r.coherent _ _ (ll (leP l i) (le_of_lt (next _))) (le_of_lt h)]

theorem Chain.path_lift (r : Chain c k s z p U l) : Path (arena c k) (thread M U p l) := by
  refine ⟨r.map,fun n => ?_⟩
  have e := leP l n
  have b := leQ l n
  rw [← r.map.cut_cut (down _) b,r.cut_eq e]
  exact ((r.runs _ e).shorten b).node

theorem Chain.projects_all (r : Chain c k s z p U l) :
    project M (projectionGraph T P k) (thread M U p l) = p := by
  apply ((projection c k).play_map r.path_lift).ext r.path.1
  intro x v
  let i : N M := ⟨x,v⟩
  have h := (projection c k).at_cut r.path_lift (S (plus l i))
  have e := ll (leP l i) (le_of_lt (next _))
  rw [r.cut_eq e,r.projects _ e] at h
  have b : i < S (plus l i) := Sle.mp (monoS (leQ l i))
  rw [← cut_get _ b,h,cut_get _ b]

theorem Chain.follow (r : Chain c k s z p U l)
    (early : Obeys (M:=M) True s z (ask k).v) :
    Follows M True s (thread M U p l) := by
  intro i _ turn
  have e := ll (leP l i) (le_of_lt (next _))
  have a : i < S (plus l i) := Sle.mp (monoS (leQ l i))
  rw [← cut_get _ a,← r.map.cut_cut (down _) (le_of_lt a),r.cut_eq e]
  rcases split_lt i (ask k) with j|j
  · have u := ll (le_of_lt (trans (earlier k) (later k))) (ll r.long e)
    rw [← cut_get _ j,← (r.runs _ e).1.cut_cut (sub_of_le u) (le_of_lt j),r.short _ e]
    exact early _ j turn
  exact r.agrees _ e _ j a turn

end IU8111DC.TreeGame.Challenge.Zero
