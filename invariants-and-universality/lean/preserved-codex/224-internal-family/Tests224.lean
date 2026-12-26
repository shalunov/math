import Law224
open IU16410 IU823FO
noncomputable section
namespace IU224
universe u
open Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 2500
variable {M : Model.{u}}

open IU863

def restrict (M : Model.{u}) (L y : M.obj) := graph M L (read M y)

def passes (M : Model.{u}) (S o : M.obj) :=
  ∀ L A, M.atPair S L A → ∀ y, M.mem y o → M.mem (restrict M L y) A

def Tests (M : Model.{u}) (J S : M.obj) :=
  (∃ e, ∀ z, M.mem z S → ∃ n : N M, read M e n.v = z) ∧
  ∀ z, M.mem z S → ∃ L A, z = M.ordered L A ∧ M.sub L J ∧ Small M L ∧
    M.sub A (space M L (degrees M))

def passed (M : Model.{u}) (J H S : M.obj) := onSet M (orbits M J H) (passes M S)

def Tested (M : Model.{u}) (I G a e J H b d T U f : M.obj) :=
  ∀ S, Tests M J S →
    (AE (fun x : Real M => passes M S (sample M J H b (rows M J d x.v))) ↔
     ∃ C, M.mem C U ∧ ∀ t, M.mem t C ↔ M.mem t T ∧
       AE (fun x : Real M => passes M S (out M I G a f t (rows M I e x.v))))

variable [Logic M] {I G a e J H b d T U f S : M.obj}

theorem passed_mem (J H S o : M.obj) :
    M.mem o (passed M J H S) ↔ M.mem o (orbits M J H) ∧ passes M S o := by
  apply on_iff
  unfold passes Sets.atPair; cell224
  all_goals first | place224 | (unfold restrict graph; apply Logic.sel; exact Logic.fixed _; code224)

theorem one_test (hJ : Small M J) {E : M.obj} (hE : M.sub E (orbits M J H)) :
    Tests M J (M.singleton (M.ordered J (M.sUnion E))) := by
  let z := M.ordered J (M.sUnion E)
  have one (x) (hx : M.mem x (M.singleton z)) : x = z :=
    ((M.pair_spec _ _ _).mp hx).elim id id
  refine ⟨⟨graph M M.omega (fun _ => z),fun x hx => ⟨0,?_⟩⟩,fun x hx =>
    ⟨J,_,one _ hx,fun _ h => h,hJ,?_⟩⟩
  · exact (lookup (Logic.fixed z) M.infinity.1.1).trans (one _ hx).symm
  intro y hy
  obtain ⟨o,ho,r⟩ := (M.union_spec _ _).mp hy
  obtain ⟨x,_,rfl⟩ := (orbits_mem _ _ _).mp (hE _ ho)
  exact (maps_iff _ _ _).mpr ((orbit_mem _ _ _ _).mp r).1

theorem one_read (act : Action M J H) {E o : M.obj} (hE : M.sub E (orbits M J H))
    (ho : M.mem o (orbits M J H)) :
    passes M (M.singleton (M.ordered J (M.sUnion E))) o ↔ M.mem o E := by
  have r (y) (hy : M.mem y o) : restrict M J y = y := by
    have p := ((rep_iff act ho _).mp hy).1
    exact M.ext _ _ fun t => (graph_iff _ (Logic.get (Logic.fixed y) Logic.root) t).trans (p.2 t).symm
  constructor
  · intro h
    obtain ⟨x,hx,hxo⟩ := (orbits_mem _ _ _).mp ho
    have a := (rep_iff act ho _).mpr ⟨hx,hxo.symm⟩
    have b := h J (M.sUnion E) ((M.pair_spec _ _ _).mpr (.inl rfl)) x a
    rw [r x a] at b
    obtain ⟨u,hu,w⟩ := (M.union_spec _ _).mp b
    rwa [hxo,((rep_iff act (hE _ hu) x).mp w).2]
  intro h L A p y hy
  obtain ⟨rfl,rfl⟩ := Logic.op (((M.pair_spec _ _ _).mp p).elim id id)
  rw [r y hy]; exact (M.union_spec _ _).mpr ⟨o,h,hy⟩

variable [Computation M] [Dyadic M]

theorem transfer_tests (ha : Maps M I (M.power M.omega) a)
    (hb : Maps M J (M.power M.omega) b) (u : UF M T U)
    (hf : Maps M (Cross M T (orbits M I G)) (orbits M J H) f)
    (ex : Exact M I G a e J H b d T U f) : Tested M I G a e J H b d T U f := by
  intro S _
  have z := (all_events ha _ _ _ _ _ _ _ u).mp ex (passed M J H S)
    (fun _ h => ((passed_mem _ _ _ _).mp h).1)
  have target (x : Real M) : M.mem (sample M J H b (rows M J d x.v)) (orbits M J H) :=
    (orbits_mem _ _ _).mpr ⟨_,draw_maps b _ hb (rows_maps _ _ _),rfl⟩
  have actual (t) (ht : M.mem t T) (x : Real M) :
      M.mem (out M I G a f t (rows M I e x.v)) (orbits M J H) :=
    hf.1 _ ((cross_mem _ _ _ _).mpr ⟨ht,(orbits_mem _ _ _).mpr
      ⟨_,draw_maps a _ ha (rows_maps _ _ _),rfl⟩⟩)
  simp only [passed_mem,target,true_and] at z
  refine z.trans (exists_congr fun C => and_congr_right fun _ =>
    forall_congr' fun t => iff_congr (Iff.rfl) (and_congr_right fun ht => ?_))
  simp only [actual t ht,true_and]

theorem finite_iff (ha : Maps M I (M.power M.omega) a)
    (hb : Maps M J (M.power M.omega) b) (u : UF M T U)
    (hf : Maps M (Cross M T (orbits M I G)) (orbits M J H) f)
    (act : Action M J H) (fin : Small M J) :
    Exact M I G a e J H b d T U f ↔ Tested M I G a e J H b d T U f := by
  refine ⟨transfer_tests ha hb u hf,fun h => (all_events ha _ _ _ _ _ _ _ u).mpr fun E he => ?_⟩
  have z := h _ (one_test fin he)
  have target (x : Real M) := one_read act he ((orbits_mem J H (sample M J H b
    (rows M J d x.v))).mpr ⟨_,draw_maps b _ hb (rows_maps _ _ _),rfl⟩)
  have actual (t) (ht : M.mem t T) (x : Real M) := one_read act he
    (hf.1 (M.ordered t (sample M I G a (rows M I e x.v))) ((cross_mem _ _ _ _).mpr
      ⟨ht,(orbits_mem _ _ _).mpr ⟨_,draw_maps a _ ha (rows_maps _ _ _),rfl⟩⟩))
  simp only [target] at z
  refine z.trans (exists_congr fun C => and_congr_right fun _ =>
    forall_congr' fun t => iff_congr (Iff.rfl) (and_congr_right fun ht => ?_))
  unfold out; simp only [sample] at actual; simp only [actual t ht]

end IU224
