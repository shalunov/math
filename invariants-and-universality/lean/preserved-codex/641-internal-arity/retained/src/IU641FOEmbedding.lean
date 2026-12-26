import IU641FOSurjections

/-! For every internal equipotent subset A of X₃, manufacture a single
injection Q → A and internal graphs for all its coordinate maps. -/
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

def constant (M : Model.{u}) (x : M.obj) := pick M.empty
  (IsSeq (fun _ : N M => x))

theorem constant_spec (M : Model.{u}) (x : M.obj) :
    IsSeq (fun _ : N M => x) (constant M x) := by
  unfold constant
  apply pick_set
  exact seq_exists (x:=fun _ => x) (V.const _)

theorem constantV {x : Γ → M.obj} (hx : V A x) :
    V A (fun a => constant M (x a)) := by
  unfold constant
  apply V.pick (V.const _)
  unfold IsSeq
  fo

theorem constant_over {x d : M.obj} (hx : M.mem x d) :
    M.mem (constant M x) (space M d) := by
  have h := constant_spec M x
  apply (space_spec M _ _).mpr
  exact ⟨fun z => (h z).trans (by simp only [seq_read h]),fun i => by rwa [seq_read h i]⟩

theorem constant_eq (M : Model.{u}) {x y : M.obj} (h : constant M x = constant M y) : x = y := by
  have eq := congrArg (fun s => read M s (0 : N M).v) h
  simpa only [seq_read (constant_spec M x),seq_read (constant_spec M y)] using eq

theorem bij_val {X Y F x : M.obj} (h : Bijection M F X Y) (hx : M.mem x X) :
    M.mem (read M F x) Y ∧ M.atPair F x (read M F x) := by
  obtain ⟨y,e,hy⟩ := h.2.1 _ hx
  obtain ⟨a,b,p,_,hb⟩ := h.1 _ e
  obtain ⟨rfl,rfl⟩ := op_inj (M:=M) p
  have er : read M F x = y := pick_spec (p:=M.atPair F x) e hy
  rw [er]
  exact ⟨hb,e⟩

theorem bij_inj {X Y F x y : M.obj} (h : Bijection M F X Y)
    (hx : M.mem x X) (hy : M.mem y X) (e : read M F x = read M F y) : x = y := by
  obtain ⟨a,_,un⟩ := h.2.2 _ (bij_val h hy).1
  exact (un _ (e ▸ (bij_val h hx).2)).trans (un _ (bij_val h hy).2).symm

theorem inverse_exists {X Y F : M.obj} (h : Bijection M F X Y) :
    ∃ G, Bijection M G Y X := by
  obtain ⟨G,g⟩ := replace X (((V.const F).rd (V.root M)).ord (V.root M))
  have pair (x y) : M.atPair G y x ↔ M.mem x X ∧ y = read M F x := by
    rw [Sets.atPair,g]
    constructor
    · rintro ⟨z,hz,e⟩
      obtain ⟨a,rfl⟩ := op_inj (M:=M) e
      exact ⟨hz,a⟩
    · rintro ⟨hx,rfl⟩
      exact ⟨_,hx,rfl⟩
  refine ⟨G,?_,?_,?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := (g _).mp hz
    exact ⟨_,_,rfl,(bij_val h hx).1,hx⟩
  · intro y hy
    obtain ⟨x,e,un⟩ := h.2.2 _ hy
    obtain ⟨a,b,l,hx,_⟩ := h.1 _ e
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) l
    obtain ⟨z,_,unique⟩ := h.2.1 _ hx
    have eq := (unique _ e).trans (unique _ (bij_val h hx).2).symm
    refine ⟨_,(pair _ _).mpr ⟨hx,eq⟩,fun u hu => un _ ?_⟩
    obtain ⟨hu',p⟩ := (pair _ _).mp hu
    rw [p]
    exact (bij_val h hu').2
  · intro x hx
    exact ⟨_,(pair _ _).mpr ⟨hx,rfl⟩,fun u hu => ((pair _ _).mp hu).2⟩

def GraphOn (M : Model.{u}) (i X Y : M.obj) :=
  (∀ z, M.mem z i ↔ ∃ x, M.mem x X ∧ z = M.ordered x (read M i x)) ∧
  ∀ x, M.mem x X → M.mem (read M i x) Y

theorem make_graph {X Y : M.obj} {f : M.obj → M.obj}
    (d : V (base M) f) (good : ∀ x, M.mem x X → M.mem (f x) Y) :
    ∃ i, GraphOn M i X Y ∧ ∀ x, M.mem x X → read M i x = f x := by
  obtain ⟨i,h⟩ := replace X ((V.root M).ord d)
  have eq (x) (hx : M.mem x X) : read M i x = f x := by
    apply pick_spec (p:=M.atPair i x)
    · exact (h _).mpr ⟨_,hx,rfl⟩
    intro y hy
    obtain ⟨u,_,e⟩ := (h _).mp hy
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) e
    rfl
  refine ⟨i,⟨fun z => (h _).trans ?_,fun x hx => by rw [eq x hx]; exact good _ hx⟩,eq⟩
  exact exists_congr fun x => and_congr_right fun hx => by rw [eq x hx]

/-- The actual graph in the model depends on A and its given bijection.
No family of representatives is used. The whole coordinate rule is a
single internal graph Q → Q^ω. -/
theorem full_injection (M : Model.{u}) (ad : AD M) (B : M.obj)
    (sub : M.sub B (X3 M)) (full : ∃ F, Bijection M F (X3 M) B) :
    ∃ i V L, GraphOn M i (Q M) B ∧
      (∀ x y, M.mem x (Q M) → M.mem y (Q M) → read M i x = read M i y → x = y) ∧
      Bijection M V (X3 M) (space M (Q M)) ∧
      (∀ a, M.mem a (grid M) → M.atPair V (cls3 M a) (vector M a)) ∧
      GraphOn M L (Q M) (space M (Q M)) ∧
      (∀ x, M.mem x (Q M) → read M L x = read M V (read M i x)) ∧
      ∀ n : N M, ∃ j, GraphOn M j (Q M) (Q M) ∧
        ∀ x, M.mem x (Q M) → read M j x = read M (read M L x) n.v := by
  obtain ⟨V₀,hv,ev⟩ := coordinate_bijection M ad
  obtain ⟨G,hg⟩ := inverse_exists hv
  obtain ⟨F,hf⟩ := full
  have good (x) (hx : M.mem x (Q M)) : M.mem (read M G (constant M x)) (X3 M) :=
    (bij_val hg (constant_over hx)).1
  obtain ⟨i,gi,ei⟩ := make_graph
    ((V.const F).rd ((V.const G).rd (constantV (V.root M))))
    (fun x hx => (bij_val hf (good x hx)).1)
  obtain ⟨L,gl,el⟩ := make_graph ((V.const V₀).rd ((V.const i).rd (V.root M)))
    (fun x hx => (bij_val hv (sub _ (gi.2 x hx))).1)
  refine ⟨i,V₀,L,gi,?_,hv,ev,gl,el,?_⟩
  · intro x y hx hy e
    rw [ei x hx,ei y hy] at e
    exact constant_eq M (bij_inj hg (constant_over hx) (constant_over hy)
      (bij_inj hf (good _ hx) (good _ hy) e))
  · intro n
    exact make_graph (((V.const L).rd (V.root M)).rd (V.const n.v))
      (fun x hx => ((space_spec M _ _).mp (gl.2 x hx)).2 n)

end IU641.FO
