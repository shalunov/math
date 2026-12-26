import Tests224
open IU16410 IU823FO
noncomputable section
namespace IU224
universe u
open Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 2500
variable {M : Model.{u}}

open IU863
variable [Logic M] {I J H b d S : M.obj}

def along (M : Model.{u}) (L h y : M.obj) :=
  graph M L fun i => read M y (read M h i)

theorem along_read (h y : M.obj) {L j : M.obj} (hj : M.mem j L) :
    read M (along M L h y) j = read M y (read M h j) :=
  lookup (Logic.get (Logic.fixed y) (Logic.get (Logic.fixed h) Logic.root)) hj

theorem along_maps {L h y X : M.obj} (s : M.sub L J) (hh : Maps M J J h) (hy : Maps M J X y) :
    Maps M L X (along M L h y) := by
  refine ⟨fun j hj => by rw [along_read _ _ hj]; exact hy.1 _ (hh.1 _ (s _ hj)),fun z => ?_⟩
  have v := Logic.get (Logic.fixed y) (Logic.get (Logic.fixed h) (Logic.root (M:=M)))
  unfold along; rw [graph_iff _ v]
  exact ⟨fun ⟨i,h,a⟩ => ⟨i,h,by rw [lookup v h,a]⟩,
    fun ⟨i,h,a⟩ => ⟨i,h,by rwa [lookup v h] at a⟩⟩

omit [Logic M] in
theorem map_eq {L X y z : M.obj} (p : Maps M L X y) (q : Maps M L X z)
    (e : ∀ i, M.mem i L → read M y i = read M z i) : y = z := by
  apply M.ext; intro t; rw [p.2,q.2]
  exact exists_congr fun i => and_congr_right fun h => by rw [e _ h]

theorem rest_maps {L X y : M.obj} (s : M.sub L J) (p : Maps M J X y) :
    Maps M L X (restrict M L y) := by
  have v := Logic.get (Logic.fixed y) (Logic.root (M:=M))
  unfold restrict
  refine ⟨fun i h => by rw [lookup v h]; exact p.1 _ (s _ h),fun z => ?_⟩
  rw [graph_iff _ v]
  exact ⟨fun ⟨i,h,a⟩ => ⟨i,h,by rw [lookup v h,a]⟩,
    fun ⟨i,h,a⟩ => ⟨i,h,by rwa [lookup v h] at a⟩⟩

theorem all_positions (act : Action M J H) {x : M.obj} (hx : Maps M J (degrees M) x)
    (ts : Tests M J S) :
    passes M S (orbit M J H x) ↔
      ∀ L A, M.atPair S L A → ∀ h, M.mem h H → M.mem (along M L h x) A := by
  have sub (L A) (a : M.atPair S L A) : M.sub L J := by
    obtain ⟨_,_,e,s,_⟩ := ts.2 _ a
    rwa [(Logic.op e).1]
  have r (L y i) (hi : M.mem i L) : read M (restrict M L y) i = read M y i :=
    lookup (Logic.get (Logic.fixed y) Logic.root) hi
  constructor
  · intro p L A a h hh
    obtain ⟨k,hk,e⟩ := act.inv h hh
    have v := along_maps (fun _ u => u) (act.maps h hh) hx
    have m := p L A a _ ((orbit_mem _ _ _ _).mpr ⟨v,k,hk,fun i hi =>
      by rw [along_read _ _ ((act.maps k hk).1 i hi),(e i hi).1]⟩)
    rwa [map_eq (rest_maps (sub L A a) v) (along_maps (sub L A a) (act.maps h hh) hx)
      (fun i hi => by rw [r _ _ _ hi,along_read _ _ (sub L A a _ hi),along_read _ _ hi])] at m
  intro p L A a y hy
  obtain ⟨v,k,hk,e⟩ := (orbit_mem _ _ _ _).mp hy
  obtain ⟨h,hh,f⟩ := act.inv k hk
  have s := sub _ _ a
  rw [map_eq (rest_maps s v) (along_maps s (act.maps h hh) hx) (fun i hi => by
    rw [r _ _ _ hi,along_read _ _ hi,← e _ ((act.maps h hh).1 i (s _ hi)),(f _ (s _ hi)).1])]
  exact p L A a h hh

def Preserves (M : Model.{u}) (J H b : M.obj) :=
  ∀ h, M.mem h H → ∀ j, M.mem j J →
    degree (tape M (read M b (read M h j))) = degree (tape M (read M b j))

variable [Computation M]

theorem move_draw (act : Action M J H) (hb : Maps M J (M.power M.omega) b)
    (p : Preserves M J H b) {h L r : M.obj} (hh : M.mem h H) (s : M.sub L J)
    (hr : Maps M J (M.power M.omega) r) :
    along M L h (draw M J b r) = draw M L (restrict M L b) (along M L h r) := by
  have v := act.maps _ hh
  apply map_eq (along_maps s v (draw_maps b r hb hr))
    (draw_maps _ _ (rest_maps s hb) (along_maps s v hr))
  intro i hi
  rw [along_read _ _ hi,sample_row b r (v.1 _ (s _ hi)) hb hr,
    sample_row _ _ hi (rest_maps s hb) (along_maps s v hr),along_read _ _ hi,
    restrict,lookup (Logic.get (Logic.fixed b) Logic.root) hi,← merge_join,← merge_join,p h hh i (s _ hi)]

theorem placement_event (act : Action M J H) (hb : Maps M J (M.power M.omega) b)
    (p : Preserves M J H b) (ts : Tests M J S) (d : M.obj) :
    AE (fun x : Real M => passes M S (sample M J H b (rows M J d x.v))) ↔
    AE (fun x : Real M => ∀ L A, M.atPair S L A → ∀ h, M.mem h H →
      M.mem (draw M L (restrict M L b) (along M L h (rows M J d x.v))) A) := by
  apply iff_of_eq; apply congrArg (AE (M:=M)); funext x; apply propext
  rw [sample,all_positions act (draw_maps b _ hb (rows_maps _ _ _)) ts]
  refine forall_congr' fun L => forall_congr' fun A => imp_congr_right fun a => ?_
  obtain ⟨_,_,e,s,_⟩ := ts.2 _ a
  have u : M.sub L J := by rwa [(Logic.op e).1]
  exact forall_congr' fun h => imp_congr_right fun hh => by
    rw [move_draw act hb p hh u (rows_maps _ _ _)]

end IU224
