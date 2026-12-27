import K852Transport
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU852FO
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y : Γ → Real M} {i j : Γ → N M}

/-- Exact witnesses for the printed sampling argument in a fixed
arbitrary membership model. The Borel code belongs to the binary graph
G. The decoded Baire graph b has Borel coordinate upper tails. -/
def Evidence (M : Model.{u}) (coin q g s : M.obj) (h : Fn M) :=
  ∃ R G b : M.obj, ∃ C E : Real M,
    Typed M R ∧ Total M R ∧ (∀ a y, Rel R a y ↔ FibreRelation M q g s a y) ∧
    Borel G C ∧ Small E ∧ (∀ a y, ¬AllOpen E a → Rel G a y → Rel R a y) ∧
    Assignment M b ∧ (∀ a : Real M, Graph (coordinate M G a) (read M b a.v)) ∧
    (∀ a, ¬AllOpen E a → Dominates M q g (point M q s a) (coordinate M G a)) ∧
    (∀ n m, IU851.Borel M (event (Above M G n m))) ∧
    LawQuantiles M coin G h ∧
    (∀ k, IU851.Borel M (event (Later M G h k)) ∧
      Upper M (read M coin (event (Later M G h k))) 1 (pow (S k))) ∧
    IU851.Borel M (event (UnboundedAt M G h)) ∧
      read M coin (event (UnboundedAt M G h)) = M.empty

/-- The literal completed-law value of the saturated all-fibres
event, for every internal graph. This requires no Borelness of q or g. -/
theorem full_preimage {Y q g s coin : M.obj} {h : Fn M}
    (map : IU851.Into M (IU851.C M) (IU851.C M) s) (law : IU851.Fair M coin)
    (v : ConullOnFibres M coin Y q g s h) :
    IU851.CompletedAt M coin (IU851.pre M s (IU851.pre M q (good M Y q g h))) M.one := by
  obtain ⟨E,e,n,k⟩ := v
  refine ⟨IU851.pre_sub _ _,IU851.C M,IU851.borel_space M,⟨E,e,n,?_⟩,law.1.one⟩
  intro z t u
  let a : Real M := ⟨z,(M.power_spec _ _).mp t⟩
  exact ⟨fun _ => t,fun _ => (IU851.mem_pre _ _ _).mpr
    ⟨t,(IU851.mem_pre _ _ _).mpr ⟨map.2 _ t,(k a u).1⟩⟩⟩

theorem induced_often {Y q g s coin W : M.obj} {h : Fn M}
    (map : IU851.Into M (IU851.C M) (IU851.C M) s) (law : IU851.Fair M coin)
    (r : Inside h) (v : ConullOnFibres M coin Y q g s h)
    (induced : ∀ A, M.sub A Y → IU851.CompletedAt M coin
      (IU851.pre M s (IU851.pre M q A)) (IU851.ind M W A)) :
    IU851.Often M W (OnFibre M q g h) := by
  have sub : M.sub (good M Y q g h) Y := fun t u => ((good_iff _ _ _ r t).mp u).1
  have eq := IU851.completed_unique law.1 (induced _ sub) (full_preimage map law v)
  refine ⟨_,(IU851.mem_ind _ _).mp eq,fun y a t u => ?_⟩
  obtain ⟨z,e⟩ := (IU851.mem_fibre _ _ _).mp u
  exact ((good_iff _ _ _ r y).mp a).2 t z e

/-- The all-fibres conclusion along every internal graph on a fair
tape. No representation theorem or sampling theorem is postulated. The
last implication verifies the pushforward for any matching laws. -/
theorem all_fibres_on_fair_tapes
    (M : Model.{u}) (ad : AD M) (Y q g s coin : M.obj)
    (onto : IU851.Surjection M Y q) (small : IU851.CountableFibres M Y q)
    (assign : Assignment M g)
    (map : IU851.Into M (IU851.C M) (IU851.C M) s)
    (law : IU851.Fair M coin) :
    ∃ H : M.obj, Graph (val M H) H ∧
      Evidence M coin q g s (val M H) ∧
      IU851.CompletedAt M coin
        (IU851.pre M s (IU851.pre M q (good M Y q g (val M H)))) M.one ∧
      (∃ D, IU851.Borel M D ∧ read M coin D = M.empty ∧
        ∀ a : Real M, ¬M.mem a.v D → ∀ t, M.mem t (IU851.C M) →
          read M q t = read M q (read M s a.v) →
          Graph (val M (read M g t)) (read M g t) ∧
          ∃ k, ∀ n, k ≤ n → val M (read M g t) n ≤ val M H n) ∧
      ∀ W μ, RepresentsBy M Y q W μ → Samples M coin μ s →
        M.mem (good M Y q g (val M H)) W ∧
        IU851.Often M W (fun y => ∀ t, M.mem t (IU851.fibre M q y) →
          ∃ k, ∀ n, k ≤ n → val M (read M g t) n ≤ val M H n) := by
  obtain ⟨R,t,u,e⟩ := relation_exists g onto small map
  obtain ⟨G,C,E,c,p,z⟩ := printed_local_selection_measure_821 M ad R t u
  obtain ⟨b,bg,bv⟩ := coordinate_graph M G
  obtain ⟨h,r,w⟩ := law_least ad law c
  have a (x) (l : ¬AllOpen E x) := (e _ _).mp (z x _ l (chosen_rel c x))
  have v := conull_of_selection law onto map c p a r w
  refine ⟨graphOf h,?_⟩
  rw [r.graph.fun_eq]
  refine ⟨r.graph,⟨R,G,b,C,E,t,u,e,c,p,z,bg,bv,a,measurable_above c,w,
    law_series law c r w,law_exception law c r w⟩,full_preimage map law v,?_,
    fun _ _ rep smp => push_completed law map r v rep smp⟩
  obtain ⟨D,d,n,k⟩ := v
  exact ⟨D,d,n,fun x m t ht y => ⟨assign.2 t ht,(k x m).2 t
    ((IU851.mem_fibre _ _ _).mpr ⟨ht,y⟩)⟩⟩
end IU852FO
