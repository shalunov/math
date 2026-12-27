import IU8101PGood
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R E μ ν I K W x U O : M.obj}

theorem box_event (p : Codes M X Dm C R) (m : N M) (O : M.obj) :
    Event (piChart M X Dm (initial M m.v)) (boxes M X Dm (initial M m.v) O) :=
  ⟨fun _ h => ((boxes_spec _ _ _ _ _ _).mp h).1,
    (bounded_chart p (n:=m) (fun _ t => t) _).mp (boxes_borel p (prefix_sub m) O)⟩

def nextTest (M : Model.{u}) (X Dm ν W O : M.obj) (m : N M) :=
  TapeMeet M (boxes M X Dm (initial M m.v) O) (good M X (initial M m.v) ν W)

theorem nextTest_event (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (m : ProductLaw M X Dm μ M.omega ν) (w : Event (piChart M X Dm M.omega) W)
    (O : M.obj) (j : N M) :
    Event (piChart M X Dm (initial M j.v)) (nextTest M X Dm ν W O j) :=
  event_meet (box_event p _ _) (good_event ad p s m (prefix_sub j) w).1

theorem hit_boxes (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (m : ProductLaw M X Dm μ M.omega ν) (w : Event (piChart M X Dm M.omega) W)
    (o : (piChart M X Dm M.omega).IsOpen ((piChart M X Dm M.omega).test O))
    (u : M.sub W O) (n : N M) (b : M.mem x (good M X (initial M n.v) ν W)) :
    ∃ j : N M, n < j ∧ PositiveCut M (read M ν (frozen M X (initial M n.v)
      (TapeMeet M (cylinder M X (initial M j.v) (boxes M X Dm (initial M j.v) O)) W) x)) := by
  obtain ⟨hx,v⟩ := (good_spec _ _ _ _ _).mp b
  let I := initial M n.v
  let F := fun j : N M => frozen M X I
    (TapeMeet M (cylinder M X (initial M j.v) (boxes M X Dm (initial M j.v) O)) W) x
  have d : V (base M) (fun z => F (asN M z)) := by
    have a := prefixV (Num.norm (V.root M)).v
    have k := vTapeMeet (vCylinder X a (boxesV X Dm a (V.const O))) (V.const W)
    apply vPart (V.const _)
    exact (patchV I (V.const x) (V.last _)).mem k.up.up
  let G := tab M M.omega fun z => if n < asN M z then F (asN M z) else M.empty
  have r (i : N M) : read M G i.v = if n < i then F i else M.empty := by
    unfold G
    rw [(tab_spec _ (V.ite ((Num.const n).lt (Num.norm (V.root M))) d (V.const M.empty))).2 _ i.ok,asN_v]
  by_contra no
  apply (positive_iff _).mp v
  apply null_cover (G:=G) ad p s (fun _ y => y) m _ _ (frozen_event p (prefix_sub n) w hx)
  · intro z h
    obtain ⟨hz,t⟩ := (frozen_spec _ _ _ _ _).mp h
    have k := (patch_any (prefix_sub n) hz hx).1
    obtain ⟨j,l,g⟩ := (exhaust p o k n).mp (u _ t)
    refine ⟨j,?_⟩
    rw [r,ite_eq_left l];unfold F;rw [frozen_spec,tapeMeet_spec,cylinder,back_spec (rest_internal _ _)]
    exact ⟨hz,⟨k,g⟩,t⟩
  · intro i
    rw [r]
    split
    · exact frozen_event p (prefix_sub n)
        (event_meet (cylinder_event (prefix_sub i) (box_event p i O)) w) hx
    exact open_event (fun _ h => (M.empty_spec _ h).elim) (fun _ h => (M.empty_spec _ h).elim)
  intro i
  rw [r]
  split
  · rename_i l
    by_contra y
    exact no ⟨i,l,(positive_iff _).mpr y⟩
  exact m.1.empty

theorem progress (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (m : ProductLaw M X Dm μ M.omega ν) (w : Event (piChart M X Dm M.omega) W)
    (o : (piChart M X Dm M.omega).IsOpen ((piChart M X Dm M.omega).test O))
    (u : M.sub W O) (n : N M) (b : M.mem x (good M X (initial M n.v) ν W)) :
    ∃ j : N M, n < j ∧ M.mem x (good M X (initial M n.v) ν
      (cylinder M X (initial M j.v) (nextTest M X Dm ν W O j))) := by
  obtain ⟨j,l,q⟩ := hit_boxes ad p s m w o u n b
  have hx := ((good_spec _ _ _ _ _).mp b).1
  have a := prefix_mono (Or.inr l : n ≤ j)
  have v := box_event p j O
  have g := event_meet (cylinder_event (prefix_sub j) v) w
  have y := good_event ad p s m (prefix_sub j) (frozen_event p (prefix_sub n) g hx)
  obtain ⟨c,d⟩ := y.2.mp q
  refine ⟨j,l,(good_spec _ _ _ _ _).mpr ⟨hx,c,?_⟩⟩
  apply pi_mono p (fun _ z => z) m.1 (cylinder_event (prefix_sub j) y.1)
    (frozen_event p (prefix_sub n) (cylinder_event (prefix_sub j) (nextTest_event ad p s m w O j)) hx)
    _ c d
  intro z
  rw [cylinder,back_spec (rest_internal _ _),frozen_spec,cylinder,cylinder,back_spec (rest_internal _ _)]
  rintro ⟨hz,i⟩
  exact ⟨hz,(patch_any (prefix_sub n) hz hx).1,
    good_meet p m.1 (prefix_sub j) w v _ (nested_good a (prefix_sub j) hx hz ν _ i)⟩

theorem probability_continuation (ad : AD M) (c : CBER M X Dm C R E)
    (s : Supplied M X Dm μ) (m : ProductLaw M X Dm μ M.omega ν)
    (w : Event (piChart M X Dm M.omega) W) (O : M.obj) (n j : N M) (l : n < j)
    (erg : ∀ i : N M, n ≤ i → i < j → RowErgodic M X Dm E μ i) :
    let I := initial M n.v
    let K := initial M j.v
    let T := nextTest M X Dm ν W O j
    let B := good M X I ν (cylinder M X K T)
    ∃ U, M.sub U (Q M X E K) ∧
      (∀ u, M.mem u (Q M X E K) → (M.mem u U ↔ ¬ Pass M X E I K B T u)) ∧
      Event (piChart M X Dm K) (pullQ M X E K U) ∧
      Event (piChart M X Dm M.omega) (cylinder M X K (pullQ M X E K U)) ∧
      read M ν (cylinder M X K (pullQ M X E K U)) = M.empty ∧
      ∀ H, M.sub H I → ∀ x, M.mem x (Part M X H) →
        read M ν (frozen M X H (cylinder M X K (pullQ M X E K U)) x) = M.empty := by
  have t := nextTest_event ad c.codes s m w O j
  have b := (good_event ad c.codes s m (prefix_sub n) (cylinder_event (prefix_sub j) t)).1
  apply probability_failure_cylinder ad c s m (prefix_mono (Or.inr l)) (n:=j) (fun _ h => h) _ b t
    (fun _ z => ((good_spec _ _ _ _ _).mp z).2)
  intro i hi u
  apply erg i _ ((lt_prefix j i).mp hi)
  exact (total n i).resolve_right (fun z => u ((lt_prefix n i).mpr z))

end IU8101.FO.Probability
