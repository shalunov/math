import IU222Meet
open IU16410 IU823FO IU823FO.Machine
noncomputable section
namespace IU222FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}

variable {I K a H B F r t : M.obj}

def support (M : Model.{u}) (I a r d : M.obj) :=
  pick M.empty (fun F => Exact M I F a r d)

theorem support_spec (M : Model.{u}) (I a r d : M.obj) :
    Exact M I (support M I a r d) a r d := by
  obtain ⟨F,e⟩ := sep I (p:=fun i => Cone M (X M a r i) d) (by unfold X row; fb222)
  have h : Exact M I F a r d := e
  rw [support,pick_spec (p:=fun F => Exact M I F a r d) h (fun _ v => exact_unique v h)]
  exact h

theorem d_support {i a r d : Γ → M.obj} (u : V A i) (v : V A a) (w : V A r) (p : V A d) :
    V A (fun t => support M (i t) (a t) (r t) (d t)) := by
  apply V.pick (r:=fun t F => Exact M (i t) F (a t) (r t) (d t)) (V.const _)
  unfold Exact X row; fb222

def family (M : Model.{u}) (I a H r : M.obj) :=
  pick M.empty (fun L => ∀ F, M.mem F L ↔
    ∃ d, M.mem d (Output M I a H r) ∧ F = support M I a r d)

theorem family_spec (M : Model.{u}) (I a H r F : M.obj) :
    M.mem F (family M I a H r) ↔ ∃ d, M.mem d (Output M I a H r) ∧ F = support M I a r d := by
  obtain ⟨s,h⟩ := replace (Output M I a H r) (f:=support M I a r) (by apply d_support <;> fo)
  rw [family,pick_spec h (fun _ e => M.ext _ _ fun z => (e z).trans (h z).symm)]
  exact h F

theorem family_fin (h : FiniteOutput M I H) (a r : M.obj) : FiniteIn M (family M I a H r) :=
  fin_image (F:=Output M I a H r) (h _ (draw_degrees _ _ _ _)).1
    (f:=support M I a r) (by apply d_support <;> fo) (family_spec _ _ _ _ _)

theorem d_family {i a h r : Γ → M.obj} (u : V A i) (v : V A a) (w : V A h) (p : V A r) :
    V A (fun t => family M (i t) (a t) (h t) (r t)) := by
  apply V.pick (r:=fun t L => ∀ F, M.mem F L ↔
    ∃ d, M.mem d (Output M (i t) (a t) (h t) (r t)) ∧ F = support M (i t) (a t) (r t) d)
    (V.const _)
  unfold Output
  repeat' first | with_reducible apply d_support | fb1

theorem family_head (h : FiniteOutput M I H) (g : Good M I a H r)
    (e : M.mem F (family M I a H r)) : Head M I F := by
  obtain ⟨d,hd,rfl⟩ := (family_spec _ _ _ _ _ _).mp e
  obtain ⟨x,rfl⟩ := (h _ (draw_degrees M I a r)).2 d hd
  obtain ⟨G,u,_,v⟩ := prune g x hd
  rw [exact_unique (support_spec _ _ _ _ _) v]
  exact u

theorem family_pos (h : FiniteOutput M I H) (g : Good M I a H r) (f : Head M I F) :
    M.mem F (family M I a H r) ↔ 0 < card M (value M I a H F r) := by
  rw [family_spec,← card_nonempty (B:=value M I a H F r) (block_total _ _ _ _ _ _).1]
  constructor
  · rintro ⟨d,hd,rfl⟩
    exact ⟨d,(read_block h g f d).mpr ⟨hd,support_spec _ _ _ _ _⟩⟩
  · rintro ⟨d,hd⟩
    obtain ⟨e,v⟩ := (read_block h g f d).mp hd
    exact ⟨_,e,exact_unique v (support_spec _ _ _ _ _)⟩

def Regular (M : Model.{u}) (I a H r : M.obj) :=
  Good M I a H r ∧ ∀ F, Head M I F → stable M I a H F r

theorem regular (m : FairFacts M) (s : FiniteSlices M) (l : CaptureFor M I)
    (c : CountableIn M I) (h : FiniteOutput M I H) (a : M.obj) :
    Typical M I (Regular M I a H) := by
  obtain ⟨A,z,u⟩ := real_list_graph h a
  exact typical_pair (good_typical m s c h z (l _ u)) (stable_all m c _ _)

theorem d_regular {i a h r : Γ → M.obj} (u : V A i) (v : V A a) (w : V A h) (p : V A r) :
    D A (fun t => Regular M (i t) (a t) (h t) (r t)) := by
  unfold Regular Good stable value Output X row erase single
  repeat' first | with_reducible apply d_included | with_reducible apply d_outside |
    with_reducible apply d_shrink | fb1

theorem family_eq (h : FiniteOutput M I H) (u : Regular M I a H r) (v : Regular M I a H t) :
    family M I a H r = family M I a H t := by
  apply M.ext
  intro F
  by_cases f : Head M I F
  · rw [family_pos h u.1 f,family_pos h v.1 f,stable_eq (u.2 F f) (v.2 F f)]
  · exact iff_of_false (fun e => f (family_head h u.1 e)) (fun e => f (family_head h v.1 e))

def maps (M : Model.{u}) (I a H : M.obj) := array M (M.power I) (blockMap M I a H)
def sizes (M : Model.{u}) (I a H t : M.obj) :=
  array M (M.power I) (fun F => (card M (value M I a H F t)).v)

theorem maps_spec (f : Head M I F) (a H : M.obj) :
    read M (maps M I a H) F = blockMap M I a H F :=
  array_read (array_spec (by apply d_blockMap <;> fo)) ((M.power_spec _ _).mpr f.1)

theorem sizes_spec (f : Head M I F) (a H t : M.obj) :
    read M (sizes M I a H t) F = (card M (value M I a H F t)).v :=
  array_read (array_spec (by unfold value; fb222)) ((M.power_spec _ _).mpr f.1)

theorem d_maps {i a h : Γ → M.obj} (u : V A i) (v : V A a) (w : V A h) :
    V A (fun t => maps M (i t) (a t) (h t)) := by
  apply V.pick (r:=fun t => ArrayOf M (M.power (i t)) (blockMap M (i t) (a t) (h t))) (V.const _)
  unfold ArrayOf; fb222

theorem d_sizes {i a h r : Γ → M.obj} (u : V A i) (v : V A a) (w : V A h) (p : V A r) :
    V A (fun t => sizes M (i t) (a t) (h t) (r t)) := by
  apply V.pick (r:=fun t => ArrayOf M (M.power (i t))
    (fun F => (card M (value M (i t) (a t) (h t) F (r t))).v)) (V.const _)
  unfold ArrayOf value; fb222

end IU222FO
