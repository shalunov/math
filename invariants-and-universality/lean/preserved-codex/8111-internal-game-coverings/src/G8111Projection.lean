import G8111Compose

/-! Continuous maps of trees induce internal maps of their branch sets. -/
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


variable {G H : M.obj}

structure Projection (T U : Tree M) (G : M.obj) : Prop where
  maps : Maps M T.nodes U.nodes G
  length : ∀ f, M.mem f T.nodes → depth U (read M G f) = depth T f
  initial : ∀ f, M.mem f T.nodes → ∀ n, n ≤ depth T f →
    cut (read M G f) n = read M G (cut f n)

def project (M : Model.{u}) (G p : M.obj) :=
  draw M M.omega (fun x => read M (read M G (cut p (S (asN M x)))) x)

theorem projectD (G : M.obj) (v : V C a) : V C (fun z => project M G (a z)) :=
  let x := V.last C
  drawD (F:=fun z y => read M (read M G (cut (a z) (S (asN M y)))) y)
    (V.const _) (((V.const G).rd (cutD v.up (Num.norm x).s)).rd x)

theorem project_exact (M : Model.{u}) (G p : M.obj) :
    Exact M M.omega (fun x => read M (read M G (cut p (S (asN M x)))) x)
      (project M G p) :=
  let x := V.root M
  draw_spec M.omega (((V.const G).rd (cutD (V.const p) (Num.norm x).s)).rd x)

theorem project_get (G p : M.obj) (n : N M) :
    read M (project M G p) n.v = read M (read M G (cut p (S n))) n.v := by
  rw [(project_exact M G p).get n.ok,asN_v]

theorem Projection.level (e : Projection T U G) (v : Path T p) (n : N M) :
    Maps M n.v U.alphabet (read M G (cut p n)) := by
  have a := finite_node (T:=U) (e.maps.2 _ (v.2 n))
  rwa [e.length _ (v.2 n),v.depth_eq] at a

theorem Projection.play_map (e : Projection T U G) (v : Path T p) :
    Maps M M.omega U.alphabet (project M G p) := by
  apply (project_exact M G p).maps
  intro x a
  let i : N M := ⟨x,a⟩
  rw [show asN M x = i from asN_v i]
  exact (e.level v (S i)).2 _ (next i)

theorem Projection.at_cut (e : Projection T U G) (v : Path T p) (n : N M) :
    cut (project M G p) n = read M G (cut p n) := by
  apply ((e.play_map v).clip (down n)).extN (e.level v n)
  intro k l
  have d := e.initial _ (v.2 n) (S k) (by rw [v.depth_eq]; exact Sle.mpr l)
  rw [v.1.cut_cut (down n) (Sle.mpr l)] at d
  exact (cut_get _ l).trans ((project_get G p k).trans (by rw [← d,cut_get _ (next k)]))

theorem Projection.path (e : Projection T U G) (v : Path T p) :
    Path U (project M G p) := by
  refine ⟨e.play_map v,fun n => ?_⟩
  rw [e.at_cut v n]
  exact e.maps.2 _ (v.2 n)

theorem Projection.graph (e : Projection T U G) :
    ∃ J, Maps M (paths T) (paths U) J ∧
      ∀ p, Path T p → read M J p = project M G p := by
  have v := draw_spec (paths T) (projectD G (V.root M))
  exact ⟨_,v.maps (fun _ a => (paths_iff _ _).mpr (e.path ((paths_iff _ _).mp a))),
    fun _ a => v.get ((paths_iff _ _).mpr a)⟩

theorem path_ext (v : Path T p) (w : Path T q) (a : ∀ n, cut p n = cut q n) : p = q := by
  apply v.1.extOmega w.1
  intro i
  rw [← cut_get p (next i),a,cut_get _ (next i)]

theorem identity_projection (T : Tree M) : Projection T T (unity M T.nodes) := by
  refine ⟨unity_map _ _,fun f a => ?_,fun f a n l => ?_⟩
  · rw [unity_get a]
  rw [unity_get a,unity_get (T.closed _ a n l)]

theorem identity_path (a : Path T p) : project M (unity M T.nodes) p = p := by
  apply path_ext ((identity_projection T).path a) a
  intro n
  rw [(identity_projection T).at_cut a,unity_get (a.2 _)]

theorem Projection.comp (e : Projection T U G) (d : Projection U R H) :
    Projection T R (chain M T.nodes G H) := by
  refine ⟨chain_map e.maps d.maps,fun f a => ?_,fun f a n l => ?_⟩
  · rw [chain_get _ _ a,d.length _ (e.maps.2 _ a),e.length _ a]
  rw [chain_get _ _ a,d.initial _ (e.maps.2 _ a) n (by rw [e.length _ a]; exact l),
    e.initial _ a _ l,chain_get _ _ (T.closed _ a _ l)]

theorem Projection.comp_path (e : Projection T U G) (d : Projection U R H) (a : Path T p) :
    project M (chain M T.nodes G H) p = project M H (project M G p) := by
  apply path_ext ((e.comp d).path a) (d.path (e.path a))
  intro n
  rw [(e.comp d).at_cut a,d.at_cut (e.path a),e.at_cut a,chain_get _ _ (a.2 _)]

end IU8111DC.TreeGame
