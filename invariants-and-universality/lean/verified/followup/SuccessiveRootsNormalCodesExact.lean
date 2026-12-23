module
public import SuccessiveRootsStagesBorelExact

@[expose] public section
universe u v w

namespace InvariantsUniversality.SuccessiveRoots
open scoped Classical InvariantsUniversality.LevelDivision InvariantsUniversality.LevelDivision.Code
open InvariantsUniversality.LevelDivision InvariantsUniversality.LevelDivision.Code
noncomputable section

abbrev Packet (S : Type u) := ℕ × Stage S

def packetValue {S : Type u} [AddCommGroup S] (p : Packet S) : H S :=
  fromStage S p.1 p.2

theorem packetValue_surjective {S : Type u} [AddCommGroup S] :
    Function.Surjective (packetValue : Packet S → H S) := by
  intro x
  obtain ⟨n,a,ha⟩ := fromStage_exists x
  exact ⟨(n,a),ha.symm⟩

def Minimal {S : Type u} [AddCommGroup S] (p : Packet S) : Prop :=
  ∀ q : Packet S, packetValue q = packetValue p → p.1 ≤ q.1

abbrev Normal (S : Type u) [AddCommGroup S] := {p : Packet S // Minimal p}

theorem normalVal_bijective {S : Type u} [AddCommGroup S] :
    Function.Bijective (fun p : Normal S => packetValue p.val) := by
  constructor
  · rintro ⟨⟨n,x⟩,hn⟩ ⟨⟨m,y⟩,hm⟩ e
    have z : n = m := Nat.le_antisymm (hn (m,y) e.symm) (hm (n,x) e)
    subst m
    exact Subtype.ext (Prod.ext rfl (fromStage_injective S n e))
  · intro x
    have e : ∃ n, ∃ a : Stage S, fromStage S n a = x := by
      obtain ⟨n,a,h⟩ := fromStage_exists x
      exact ⟨n,a,h.symm⟩
    let n := Nat.find e
    have h := Nat.find_spec e
    obtain ⟨a,ha⟩ := h
    exact ⟨⟨(n,a),fun q hq => Nat.find_min' e ⟨q.2,hq.trans ha⟩⟩,ha⟩

def normalEquiv {S : Type u} [AddCommGroup S] : H S ≃ Normal S :=
  (Equiv.ofBijective (fun p : Normal S => packetValue p.val) normalVal_bijective).symm

theorem normalEquiv_value {S : Type u} [AddCommGroup S] (x : H S) :
    packetValue (normalEquiv x).val = x :=
  normalEquiv.symm_apply_apply x

theorem stageMap_injective {S : Type u} [AddCommGroup S] {n m : ℕ} (h : n ≤ m) :
    Function.Injective (stageMap S n m h) := advanceSteps_injective S n (m-n)

theorem packetValue_eq_at {S : Type u} [AddCommGroup S] (p q : Packet S) {n : ℕ}
    (hp : p.1 ≤ n) (hq : q.1 ≤ n) :
    packetValue p = packetValue q ↔ stageMap S p.1 n hp p.2 = stageMap S q.1 n hq q.2 := by
  change fromStage S p.1 p.2 = fromStage S q.1 q.2 ↔ _
  rw [← fromStage_later hp, ← fromStage_later hq]
  exact (fromStage_injective S n).eq_iff

theorem packetValue_eq_measurable {S : Type*} [AddCommGroup S] [MeasurableSpace S] [StandardBorelSpace S]
    (ha : Measurable (fun x : S × S => x.1 + x.2)) (hn : Measurable (fun x : S => -x)) :
    MeasurableSet {q : Packet S × Packet S | packetValue q.1 = packetValue q.2} := by
  let : StandardBorelSpace (Free S) := codedFinsupp_standardBorel (labels_measurable_lt S)
  let w i j (q : Packet S × Packet S) :=
    stageMap S i (max i j) (Nat.le_max_left _ _) q.1.2 =
      stageMap S j (max i j) (Nat.le_max_right _ _) q.2.2
  have x (i j : ℕ) : MeasurableSet {q : Packet S × Packet S | w i j q} :=
    measurableSet_eq_fun ((stageMap_measurable ha hn _).comp measurable_fst.snd)
      ((stageMap_measurable ha hn _).comp measurable_snd.snd)
  have e : {q : Packet S × Packet S | packetValue q.1 = packetValue q.2} =
      {q | ∀ i j : ℕ, q.1.1 = i ∧ q.2.1 = j → w i j q} := by
    ext q
    constructor
    · intro h i j e
      rcases e with ⟨rfl,rfl⟩
      exact (packetValue_eq_at q.1 q.2 (Nat.le_max_left _ _) (Nat.le_max_right _ _)).mp h
    · intro h
      exact (packetValue_eq_at q.1 q.2 (Nat.le_max_left _ _) (Nat.le_max_right _ _)).mpr
        (h q.1.1 q.2.1 ⟨rfl,rfl⟩)
  rw [e]
  exact measurable_forall _ (fun i => measurable_forall _ (fun j => measurable_imp
    ((measurableSet_eq_fun measurable_fst.fst measurable_const).inter
      (measurableSet_eq_fun measurable_snd.fst measurable_const)) (x i j)))

theorem minimal_iff {S : Type u} [AddCommGroup S] (p : Packet S) :
    Minimal p ↔ ∀ (n : ℕ) (h : n < p.1), p.2 ∉ Set.range (stageMap S n p.1 h.le) := by
  constructor
  · intro h n hn
    rintro ⟨a,ha⟩
    have he : packetValue (n,a) = packetValue p :=
      (packetValue_eq_at (n,a) p hn.le le_rfl).mpr (by rwa [stageMap_self])
    exact (not_le_of_gt hn) (h (n,a) he)
  · intro h q e
    by_contra! hh
    have hq := (packetValue_eq_at q p hh.le le_rfl).mp e
    rw [stageMap_self] at hq
    exact h q.1 hh ⟨q.2,hq⟩

theorem minimal_measurable {S : Type*} [AddCommGroup S] [MeasurableSpace S] [StandardBorelSpace S]
    (ha : Measurable (fun x : S × S => x.1 + x.2)) (hn : Measurable (fun x : S => -x)) :
    MeasurableSet {p : Packet S | Minimal p} := by
  let : StandardBorelSpace (Free S) := codedFinsupp_standardBorel (labels_measurable_lt S)
  let P (n m : ℕ) : Set (Stage S) := if h : n < m then Set.range (stageMap S n m h.le) else ∅
  have hp (n m : ℕ) : MeasurableSet (P n m) := by
    by_cases h : n < m
    · simpa only [P,dite_eq_left h] using
        ((stageMap_measurable ha hn h.le).measurableEmbedding (stageMap_injective h.le)).measurableSet_range
    · simp [P,h]
  have e : {p : Packet S | Minimal p} = {p | ∀ n m : ℕ, p.1 = m → p.2 ∉ P n m} := by
    ext p
    rw [Set.mem_ofPred_eq,minimal_iff]
    constructor
    · intro h n m e
      subst m
      by_cases g : n < p.1
      · simpa only [P,dite_eq_left g] using h n g
      · simp [P,g]
    · intro h n g
      simpa only [P,dite_eq_left g] using h n p.1 rfl
  rw [e]
  exact measurable_forall _ (fun n => measurable_forall _ (fun m => measurable_imp
    (measurableSet_eq_fun measurable_fst measurable_const) (measurable_snd (hp n m).compl)))

/-- Normal forms are the Borel subspace of least-stage packets. -/
@[instance_reducible] def normalMeasurableSpace {S : Type*} [AddCommGroup S] [MeasurableSpace S] [StandardBorelSpace S] :
    MeasurableSpace (H S) := MeasurableSpace.comap normalEquiv inferInstance

scoped instance hMeasurableSpace {S : Type*} [AddCommGroup S] [MeasurableSpace S]
    [StandardBorelSpace S] : MeasurableSpace (H S) := normalMeasurableSpace

theorem h_standardBorel {S : Type*} [AddCommGroup S] [MeasurableSpace S] [StandardBorelSpace S]
    (ha : Measurable (fun x : S × S => x.1 + x.2)) (hn : Measurable (fun x : S => -x)) :
    StandardBorelSpace (H S) := by
  let : StandardBorelSpace (Free S) := codedFinsupp_standardBorel (labels_measurable_lt S)
  let : StandardBorelSpace (Normal S) := (minimal_measurable ha hn).standardBorel
  exact measuredModelOfEquiv (normalEquiv : H S ≃ Normal S)

theorem normalEquiv_measurable {S : Type*} [AddCommGroup S] [MeasurableSpace S] [StandardBorelSpace S] :
    Measurable (normalEquiv : H S → Normal S) := comap_measurable _

theorem packetValue_measurable {S : Type*} [AddCommGroup S] [MeasurableSpace S] [StandardBorelSpace S]
    (ha : Measurable (fun x : S × S => x.1 + x.2)) (hn : Measurable (fun x : S => -x)) :
    Measurable (packetValue : Packet S → H S) := by
  let : StandardBorelSpace (Free S) := codedFinsupp_standardBorel (labels_measurable_lt S)
  let : StandardBorelSpace (Normal S) := (minimal_measurable ha hn).standardBorel
  let G : Set (Packet S × Normal S) := {p | packetValue p.1 = packetValue p.2.val}
  have hG : MeasurableSet G :=
    (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)) (packetValue_eq_measurable ha hn)
  let : StandardBorelSpace G := hG.standardBorel
  let f (p : G) : Packet S := p.val.1
  have hf : Measurable f := measurable_fst.comp measurable_subtype_coe
  have hi : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    refine Prod.ext h (normalVal_bijective.1 ?_)
    exact a.property.symm.trans ((congrArg packetValue h).trans b.property)
  have eq (p : Packet S) : (p,normalEquiv (packetValue p)) ∈ G :=
    (normalEquiv_value (packetValue p)).symm
  let : Nonempty G := ⟨⟨(0,0),normalEquiv (packetValue (0,0))⟩,eq (0,0)⟩
  let emb := hf.measurableEmbedding hi
  apply measurable_comap_iff.mpr
  have h := (measurable_snd.comp measurable_subtype_coe).comp emb.measurable_invFun
  convert h using 1
  funext p
  exact (congrArg (fun w : G => w.val.2) (emb.leftInverse_invFun ⟨_,eq p⟩)).symm

end
end InvariantsUniversality.SuccessiveRoots
#print axioms InvariantsUniversality.SuccessiveRoots.h_standardBorel
#print axioms InvariantsUniversality.SuccessiveRoots.packetValue_measurable
