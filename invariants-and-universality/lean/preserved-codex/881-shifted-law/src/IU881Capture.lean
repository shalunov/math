import IU881RowGame
/-! A captured row is an actual almost-sure Turing reduction on one
cone. If a target position captures no row, the Martin variable drops
out entirely, leaving a single map on vectors inside the same model. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v : M.obj} {k n m l : N M}
variable {I J a b σ F c d j₀ i₀ j₁ : M.obj}


def readsAt (M : Model.{u}) (I a F j i d : M.obj) :=
  Fair M fun z => below M (read M (vector M I a z) i) (coord M I a F j d z)

def captures (M : Model.{u}) (I a F j i : M.obj) :=
  M.mem i I ∧ cones M (readsAt M I a F j i)

theorem readsD (I a F : M.obj) (u : V A f) (v : V A g) (w : V A h) :
    D A fun x => readsAt M I a F (f x) (g x) (h x) := by
  apply fairD
  intro Δ B l t e s
  have z := vectorV I a s
  exact belowD (z.rd (v.pull e))
    ((secondV ((V.const F).rd ((w.pull e).ord z))).rd (u.pull e))

theorem capturesD (I a F : M.obj) (u : V A f) (v : V A g) :
    D A fun x => captures M I a F (f x) (g x) := by
  refine (v.mem (V.const _)).and (conesD ?_)
  exact readsD I a F u.up.up v.up.up (V.degree (RV.view (V.last _)))

def query (M : Model.{u}) (I a F j : M.obj) :=
  cut M (cross M I (degrees M)) fun p =>
    readsAt M I a F j (first M p) (second M p)

theorem query_mem (I a F j i : M.obj) (hd : M.mem d (degrees M)) :
    M.mem (M.ordered i d) (query M I a F j) ↔ M.mem i I ∧ readsAt M I a F j i d := by
  unfold query
  rw [mem_cut _ (readsD _ _ _ (V.const _) (firstV (V.root _)) (secondV (V.root _))),
    fst_pair,snd_pair]
  apply and_congr_left; intro _
  refine ⟨?_,fun v => in_cross v hd⟩
  intro h
  obtain ⟨t,w,ht,_,e⟩ := (mem_cross _ _ _).mp h
  rwa [(op_inj (M:=M) e).1]

def pinned (M : Model.{u}) (I F j d : M.obj) :=
  graphOn M (vectors M I) fun v => read M (second M (read M F (M.ordered d v))) j

theorem pinned_maps (hf : Maps M (source M I) (source M J) F)
    (hj : M.mem j₀ J) (hd : M.mem d (degrees M)) :
    Maps M (vectors M I) (degrees M) (pinned M I F j₀ d) := by
  apply maps_graph ((secondV ((V.const _).rd ((V.const _).ord (V.root M)))).rd (V.const _))
  intro v hv
  obtain ⟨x,y,_,hy,e⟩ := (mem_cross _ _ _).mp (hf.2 _ (in_cross hd hv))
  rw [e,snd_pair]
  exact ((mem_vectors _ _).mp hy).2 _ hj

theorem pinned_read (I a F j d : M.obj) (z : Real M) :
    read M (pinned M I F j d) (vector M I a z) = coord M I a F j d z :=
  rd_graph ((secondV ((V.const _).rd ((V.const _).ord (V.root M)))).rd (V.const _))
    (vector_in _ _ _)

/-- A single internal map of an ordinary random vector, with no Martin
variable or parameter in the two probability tests. -/
def lostRow (M : Model.{u}) :=
  ∃ I a H, lists M I a ∧ Maps M (vectors M I) (degrees M) H ∧
    (∀ t, ¬ Fair M (fun z => read M H (vector M I a z) = t)) ∧
    ∀ i, M.mem i I → ¬ Fair M (fun z =>
      below M (read M (vector M I a z) i) (read M H (vector M I a z)))

theorem capture_or_loss (ad : AD M) (ia : lists M I a)
    (hf : Maps M (source M I) (source M J) F) (hj : M.mem j₀ J)
    (random : cones M fun d => ∀ t, ¬ Fair M (fun z => coord M I a F j₀ d z = t)) :
    (∃ i, captures M I a F j₀ i) ∨ lostRow M := by
  rcases uniform_position ad (query M I a F j₀) with ⟨i,x,hx⟩|h
  · have u (y) (hy : TLe x y) := (query_mem _ _ _ _ _ (in_degrees _)).mp (hx y hy)
    exact .inl ⟨i.v,(u _ (TLe.refl x)).1,x,fun y hy => (u y hy).2⟩
  · obtain ⟨x,hx⟩ := cones_inter random h
    obtain ⟨r,t⟩ := hx x (TLe.refl _)
    refine .inr ⟨I,a,_,ia,pinned_maps hf hj (in_degrees x),fun q e => r q ?_,
      fun i hi e => ?_⟩
    · exact e.mono fun z hz => by rwa [pinned_read] at hz
    · apply t ⟨i,index_nat ia _ hi⟩
      apply (query_mem _ _ _ _ _ (in_degrees _)).mpr
      exact ⟨hi,e.mono fun z hz => by rwa [pinned_read] at hz⟩

end IU881.Shift
