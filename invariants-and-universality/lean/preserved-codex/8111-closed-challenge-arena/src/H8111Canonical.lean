import H8111Decision

/-! The inverse before the challenge pairs each original move with the true residual after that move. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {a b c d : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {A B X Y Z U R Q H f g h p s x y z : M.obj} {n m k l : N M}


def decoration (T : Tree M) (f x : M.obj) :=
  M.ordered (read M f x) (residual T T.nodes (cut f (S (asN M x))))

def canonical (T : Tree M) (f : M.obj) := draw M (depth T f).v (decoration T f)

theorem decorationD (T : Tree M) (e : V C a) (u : V C b) :
    V C (fun t => decoration T (a t) (b t)) :=
  (e.rd u).ord (resD T (V.const _) (cutD e (Num.norm u).s))

theorem canonicalD (T : Tree M) (e : V C a) :
    V C (fun t => canonical T (a t)) :=
  drawD (F:=fun t => decoration T (a t)) (depthD T e) (decorationD T e.up (V.last C))

theorem canonical_exact (T : Tree M) (f : M.obj) :
    Exact M (depth T f).v (decoration T f) (canonical T f) :=
  draw_spec _ (decorationD T (V.const f) (V.root M))

theorem canonical_get (e : n < depth T f) :
    read M (canonical T f) n.v =
      M.ordered (read M f n.v) (residual T T.nodes (cut f (S n))) := by
  rw [(canonical_exact T f).get e,decoration,asN_v]

theorem canonical_map (v : M.mem f T.nodes) :
    Maps M (depth T f).v (alphabet T) (canonical T f) :=
  (canonical_exact _ _).maps fun _ h =>
    pair_letter ((finite_node (T:=T) v).2 _ h) (res_sub _ _ _)

theorem canonical_plain (v : M.mem f T.nodes) (e : n ≤ depth T f) :
    plain (canonical T f) n = cut f n := by
  apply (plain_map (canonical_map v) (sub_of_le e)).extN
    ((finite_node (T:=T) v).clip (sub_of_le e))
  intro i t
  rw [plain_get _ t,canonical_get (tll t e),fst_pair,clip_get _ t]

theorem canonical_residual (e : n ≤ depth T f) :
    carried T (canonical T f) n = residual T T.nodes (cut f n) := by
  rcases casesN n with rfl|⟨i,rfl⟩
  · rw [carried_zero,cut_zero,res_root]
  rw [carried_s,canonical_get (Sle.mp e),snd_pair]

theorem canonical_cut (v : M.mem f T.nodes) (e : n ≤ depth T f) :
    cut (canonical T f) n = canonical T (cut f n) := by
  have a := canonical_map (T:=T) (T.closed f v n e)
  rw [dcut v e] at a
  apply ((canonical_map v).clip (sub_of_le e)).extN a
  intro i l
  rw [clip_get _ l,canonical_get (tll l e),canonical_get (show i < depth T (cut f n) from
    by rw [dcut v e]; exact l),cut_get _ l,
    (finite_node (T:=T) v).cut_cut (sub_of_le e) (Sle.mpr l)]

theorem ordinary_rule (T : Tree M) (U : M.obj) (k : N M) (v : M.mem f T.nodes)
    (h : n < depth T f) (l : n < ask k) :
    Rule T U k n (carried T (canonical T f) n) (plain (canonical T f) (S n))
      (carried T (canonical T f) (S n)) := by
  have b := le_of_lt h
  have d := Sle.mpr h
  rw [canonical_plain v d,canonical_residual b,canonical_residual d,
    rule_plain (ne_of_lt l) (ne_of_lt (trans l (earlier k)))]
  have u := T.closed _ v _ d
  have w := common (initial v b) (initial v d) v
    (by rw [dcut v b,dcut v d]; exact le_of_lt (next _))
  exact ⟨(mem_res _ _ _ _).mpr ⟨u,.inl w⟩,
    (res_nested (R:=T.nodes) (fun _ t => t) u w).symm⟩

theorem canonical_run (U : M.obj) (v : M.mem f T.nodes) (l : depth T f ≤ ask k) :
    Run T U k (depth T f) (canonical T f) := by
  refine ⟨canonical_map v,fun i h => ?_⟩
  have d := ordinary_rule T U k v h (tll h l)
  have w : Pruned T (carried T (canonical T f) i) := by
    rw [canonical_residual (le_of_lt h)]
    exact (full_pruned T).res (T.closed _ v _ (le_of_lt h))
  exact ⟨d,rule_retains w d⟩

theorem left_inverse (v : M.mem f T.nodes) (l : depth T f ≤ ask k) (U : M.obj) :
    read M (projectionGraph T U k) (canonical T f) = f := by
  rw [project_read (canonical_run U v l),canonical_plain v (refl _),
    (finite_node (T:=T) v).cut_self]

theorem right_inverse (e : Run T U k n z) (l : n ≤ ask k) :
    canonical T (read M (projectionGraph T U k) z) = z := by
  rw [project_read e]
  have d := canonical_map (T:=T) (e.projected (refl n))
  rw [e.length (refl n)] at d
  apply d.extN e.1
  intro i w
  have b := e.before (Sle.mpr w) (ll (Sle.mpr w) l)
  rw [carried_s] at b
  rw [canonical_get (show i < depth T (plain z n) from by rw [e.length (refl n)]; exact w),
    plain_get _ w,plain_cut e.1 (Sle.mpr w),← b]
  exact letter_exact (e.1.2 _ w)

end IU8111DC.TreeGame.Challenge
