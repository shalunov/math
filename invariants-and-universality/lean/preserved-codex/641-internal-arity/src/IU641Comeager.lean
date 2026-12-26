import IU641Baire
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


def WitnessOpen (M : Model.{u}) (U r : M.obj) :=
  M.mem r (cantor M) ∧ DenseCode M r ∧
    ∀ y, M.mem y (cantor M) → Through M r y → M.mem y U

def covers (M : Model.{u}) (U : M.obj) := pick M.empty fun B =>
  ∀ r, M.mem r B ↔ WitnessOpen M U r

def largeSets (M : Model.{u}) := pick M.empty fun C =>
  ∀ U, M.mem U C ↔ M.mem U (M.power (cantor M)) ∧ ∃ r, WitnessOpen M U r

theorem witnessD {U r : Γ → M.obj} (hu : V A U) (hr : V A r) :
    D A (fun a => WitnessOpen M (U a) (r a)) := by
  unfold WitnessOpen DenseCode Through
  repeat' first | with_reducible apply Num.look | with_reducible apply D.pre | fo2

theorem coversV {U : Γ → M.obj} (hu : V A U) : V A (fun a => covers M (U a)) := by
  unfold covers
  apply V.pick (V.const _)
  repeat' first | with_reducible apply witnessD | fo1

theorem covers_spec (M : Model.{u}) (U r : M.obj) :
    M.mem r (covers M U) ↔ WitnessOpen M U r := by
  apply pick_set
  obtain ⟨B,h⟩ := sep (cantor M) (witnessD (V.const U) (V.root M))
  exact ⟨B,fun z => (h _).trans ⟨And.right,fun e => ⟨e.1,e⟩⟩⟩

theorem large_spec (M : Model.{u}) (U : M.obj) :
    M.mem U (largeSets M) ↔ M.sub U (cantor M) ∧ ∃ r, WitnessOpen M U r := by
  rw [← M.power_spec]
  apply pick_set
  apply sep
  repeat' first | with_reducible apply witnessD | fo1

theorem simultaneous_baire (ad : AD M) {s : M.obj} (all : M.mem s (space M (largeSets M))) :
    ∃ x y, M.mem x (cantor M) ∧ M.mem y (cantor M) ∧ ¬ E0 M x y ∧
      ∀ n : N M, M.mem x (read M s n.v) ∧ M.mem y (read M s n.v) := by
  obtain ⟨C,e⟩ := IU823FO.seq_exists M (f:=fun i => covers M (read M s i.v))
    (coversV ((V.const s).rd (Num.norm (V.root M)).v))
  have ne (i : N M) : ∃ r : Real M, M.mem r.v (read M C i.v) := by
    obtain ⟨r,h⟩ := ((large_spec M _).mp (((space_spec M _ _).mp all).2 i)).2
    rw [e]
    exact ⟨⟨r,(M.power_spec _ _).mp h.1⟩,(covers_spec M _ _).mpr h⟩
  obtain ⟨r,⟨R,g⟩,a⟩ := countable_choice_reals M ad C ne
  have good (i : N M) : WitnessOpen M (read M s i.v) (arr M R i) := by
    have h := a i
    rw [e] at h
    rw [arr,seq_read g]
    exact (covers_spec M _ _).mp h
  have d (i) := (good i).2.1
  obtain ⟨x,hx,_,p⟩ := baire_skip d M.empty
  obtain ⟨y,hy,u,q⟩ := baire_skip d x
  exact ⟨x,y,hx,hy,u,fun i => ⟨(good i).2.2 _ hx (p i),(good i).2.2 _ hy (q i)⟩⟩

theorem category_base (M : Model.{u}) (ad : AD M) : CategoryBase M (largeSets M) := by
  refine ⟨fun U h => ((large_spec M U).mp h).1,?_,?_,fun s h => simultaneous_baire ad h⟩
  · intro U V h g
    obtain ⟨s,e⟩ := seq_exists (M:=M) (x:=fun i => if i = 0 then U else V) (by
      apply IU823FO.V.ite <;> fo)
    have sm : M.mem s (space M (largeSets M)) := by
      apply (space_spec M _ _).mpr
      refine ⟨fun z => (e z).trans (by simp only [seq_read e]),?_⟩
      intro i
      rw [seq_read e]
      split <;> assumption
    obtain ⟨x,_,_,_,_,f⟩ := simultaneous_baire ad sm
    have a := (f 0).1
    have b := (f (S 0)).1
    rw [seq_read e,ite_eq_left rfl] at a
    rw [seq_read e,ite_eq_right (sn _)] at b
    exact ⟨x,a,b⟩
  · intro U V h s b
    obtain ⟨r,hr,d,t⟩ := ((large_spec M U).mp h).2
    exact (large_spec M V).mpr ⟨b,r,hr,d,fun y hy e => s _ (t y hy e)⟩

/-- The injection and the least nongeneric coordinate are produced
together, in the same internal family of comeager sets, for every full B. -/
theorem located (M : Model.{u}) (ad : AD M) {B H : M.obj} (b : Full M (X3 M) B)
    (h : Bijection M H (X3 M) (space M (Q M)))
    (eh : ∀ x, M.mem x (grid M) → M.atPair H (cls3 M x) (vector M x)) :
    ∃ i L, ∃ j : N M, GraphOn M i (Q M) B ∧
      (∀ x y, M.mem x (Q M) → M.mem y (Q M) → read M i x = read M i y → x = y) ∧
      GraphOn M L (Q M) (space M (Q M)) ∧
      (∀ q, M.mem q (Q M) → read M L q = read M H (read M i q)) ∧
      (∃ f, GraphOn M f (Q M) (Q M) ∧ ∀ q, M.mem q (Q M) → read M f q = coord M L q j) ∧
      ¬ Generic M (largeSets M) L j ∧
      ∀ k, k < j → M.mem (pool M (largeSets M) L k) (largeSets M) ∧
        Flat M L (pool M (largeSets M) L k) k := by
  obtain ⟨i,K,L,ig,inj,g,eg,lg,e,f⟩ := full_injection M ad B b.1 b.2
  have linj (x y) (hx : M.mem x (Q M)) (hy : M.mem y (Q M))
      (r : read M L x = read M L y) : x = y := by
    rw [e x hx,e y hy] at r
    exact inj x y hx hy (bij_inj g (b.1 _ (ig.2 _ hx)) (b.1 _ (ig.2 _ hy)) r)
  obtain ⟨j,a,r⟩ := first_varying (category_base M ad) lg linj
  exact ⟨i,L,j,ig,inj,lg,fun q hq => (e _ hq).trans (sameCoord g eg h eh (b.1 _ (ig.2 _ hq))),
    f j,a,r⟩

end IU641.FO
