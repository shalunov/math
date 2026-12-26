import Simultaneous224
open IU16410 IU823FO
noncomputable section
namespace IU224
universe u
open Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 2500
variable {M : Model.{u}}

open IU863

def through (M : Model.{u}) (J H b d S : M.obj) :=
  AE (fun x : Real M => ∀ L A, M.atPair S L A → ∀ h, M.mem h H →
    M.mem (draw M L (restrict M L b) (along M L h (rows M J d x.v))) A)

def Family (M : Model.{u}) (I G a e J H b d T U f : M.obj) :=
  ∀ R, (∀ n : N M, Tests M J (read M R n.v)) → ∃ C, M.mem C U ∧ M.sub C T ∧
    ∀ t, M.mem t C → ∀ n : N M,
      (through M J H b d (read M R n.v) ↔ AE (fun x : Real M =>
        passes M (read M R n.v) (out M I G a f t (rows M I e x.v))))

def Witness (M : Model.{u}) (I G J H T : M.obj) :=
  space M (Cross M T (orbits M I G)) (orbits M J H)

def RK (M : Model.{u}) (I G a e J H b d T U : M.obj) :=
  ∃ f, M.mem f (Witness M I G J H T) ∧ Exact M I G a e J H b d T U f

variable [Logic M] [Computation M] [Dyadic M]
  {I G a e J H b d T U f : M.obj}
  (ha : Maps M I (M.power M.omega) a) (hb : Maps M J (M.power M.omega) b)
  (act : Action M J H) (p : Preserves M J H b) (u : UF M T U)

include ha hb act p u

theorem forward_family [Moves M] (ad : AD M)
    (hf : M.mem f (Witness M I G J H T)) (ex : Exact M I G a e J H b d T U f) :
    Family M I G a e J H b d T U f := by
  intro R ts
  let F := fun n => passed M J H (read M R n)
  have v : V (base M) F := by
    unfold F passed; apply setV; unfold passes Sets.atPair; cell224
    all_goals first | place224 | (unfold restrict graph; apply Logic.sel; exact Logic.fixed _; code224)
  let E := graph M M.omega F
  have q (n : N M) : read M E n.v = passed M J H (read M R n.v) := lookup v n.ok
  have sub (n : N M) : M.sub (read M E n.v) (orbits M J H) := by
    rw [q]; exact fun o h => ((passed_mem _ _ _ _).mp h).1
  obtain ⟨C,c,k⟩ := countable_transfer ad u ha ex E sub
  refine ⟨C,c,u.sub _ c,fun t ht n => ?_⟩
  have target (x : Real M) : M.mem (sample M J H b (rows M J d x.v)) (orbits M J H) :=
    (orbits_mem _ _ _).mpr ⟨_,draw_maps b _ hb (rows_maps _ _ _),rfl⟩
  have actual (x : Real M) : M.mem (out M I G a f t (rows M I e x.v)) (orbits M J H) :=
    ((maps_iff _ _ _).mp hf).1 _ ((cross_mem _ _ _ _).mpr ⟨u.sub _ c _ ht,
      (orbits_mem _ _ _).mpr ⟨_,draw_maps a _ ha (rows_maps _ _ _),rfl⟩⟩)
  have z := k t ht n
  simp only [q,passed_mem,target,actual,true_and] at z
  exact (placement_event act hb p (ts n) d).symm.trans z

omit ha in
theorem family_tested (h : Family M I G a e J H b d T U f) :
    Tested M I G a e J H b d T U f := by
  intro S ts
  let R := graph M M.omega fun _ => S
  have eq (n : N M) : read M R n.v = S := lookup (Logic.fixed S) n.ok
  obtain ⟨C,c,_,k⟩ := h R (fun n => by rw [eq]; exact ts)
  have agree (t) (ht : M.mem t C) := k t ht 0
  simp only [eq] at agree
  let B := fun t => onSet M (rawSpace M I) fun r => passes M S (out M I G a f t r)
  let Z := onSet M T fun t => M.mem (B t) (conull M I e)
  have passD {Γ : Type u} {A : Ctx M Γ} {o : Γ → M.obj} (ho : V A o) :
      D A (fun x => passes M S (o x)) := by
    unfold passes Sets.atPair; cell224
    all_goals first | place224 | (unfold restrict graph; apply Logic.sel; exact Logic.fixed _; code224)
  have vd {Γ : Type u} {A : Ctx M Γ} {t r : Γ → M.obj} (ht : V A t) (hr : V A r) :
      D A (fun y => passes M S (out M I G a f (t y) (r y))) :=
    passD (Logic.get (Logic.fixed f) (Logic.pair ht (orbitV I G (drawV I a hr))))
  have v : V (base M) B := by unfold B; apply setV; apply vd <;> code224
  have z (t) : M.mem t Z ↔ M.mem t T ∧ AE (fun x : Real M =>
      passes M S (out M I G a f t (rows M I e x.v))) := by
    have r (x) : M.mem x (B t) ↔ M.mem x (rawSpace M I) ∧ passes M S (out M I G a f t x) :=
      on_iff _ (vd (Logic.fixed t) Logic.root) _
    unfold Z
    rw [on_iff _ (Logic.mem v (Logic.fixed _)),conull_mem (I:=I) (fun x hx => ((r x).mp hx).1)]
    simp only [r,rawSpace,maps_iff,rows_maps,true_and]
  rw [placement_event act hb p ts d]
  constructor
  · intro y
    exact ⟨Z,u.up _ _ c (fun t ht => (z _).mpr ⟨u.sub _ c _ ht,(agree _ ht).mp y⟩)
      (fun t ht => ((z _).mp ht).1),z⟩
  rintro ⟨D,g,w⟩
  apply Classical.byContradiction; intro no; apply u.proper
  exact combine u c g (fun t ht => (M.empty_spec _ ht).elim) (fun t a b =>
    (no ((agree t a).mpr ((w t).mp b).2)).elim)

theorem finite_RK [Moves M] (ad : AD M) (fin : Small M J) :
    RK M I G a e J H b d T U ↔
      ∃ f, M.mem f (Witness M I G J H T) ∧ Family M I G a e J H b d T U f := by
  refine exists_congr fun f => and_congr_right fun hf =>
    ⟨forward_family ha hb act p u ad hf,fun h => ?_⟩
  exact (finite_iff ha hb u ((maps_iff _ _ _).mp hf) act fin).mpr (family_tested hb act p u h)

end IU224
