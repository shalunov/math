module
public import SuccessiveRootsNormalCodesExact

@[expose] public section
universe u v w

namespace InvariantsUniversality.SuccessiveRoots
open scoped Classical InvariantsUniversality.LevelDivision InvariantsUniversality.LevelDivision.Code
open InvariantsUniversality.LevelDivision InvariantsUniversality.LevelDivision.Code
noncomputable section

theorem fromStage_measurable {S : Type*} [AddCommGroup S] [MeasurableSpace S] [StandardBorelSpace S]
    (ha : Measurable (fun x : S × S => x.1 + x.2)) (hn : Measurable (fun x : S => -x)) (n : ℕ) :
    Measurable (fromStage S n : Stage S → H S) :=
  (packetValue_measurable ha hn).comp (measurable_const.prodMk measurable_id)

theorem baseEmbed_measurable {S : Type*} [AddCommGroup S] [MeasurableSpace S] [StandardBorelSpace S]
    (ha : Measurable (fun x : S × S => x.1 + x.2)) (hn : Measurable (fun x : S => -x)) :
    Measurable (baseEmbed S : S → H S) :=
  (fromStage_measurable ha hn 0).comp (measurable_id.prodMk measurable_const)

def addPackets {S : Type*} [AddCommGroup S] (p q : Packet S) : Packet S :=
  (max p.1 q.1, stageMap S p.1 (max p.1 q.1) (Nat.le_max_left _ _) p.2 +
    stageMap S q.1 (max p.1 q.1) (Nat.le_max_right _ _) q.2)

theorem addPackets_value {S : Type*} [AddCommGroup S] (p q : Packet S) :
    packetValue (addPackets p q) = packetValue p + packetValue q := by
  change fromStage S (max p.1 q.1) (_+_) = _
  rw [map_add,fromStage_later,fromStage_later]
  rfl

theorem addPackets_measurable {S : Type*} [AddCommGroup S] [MeasurableSpace S] [StandardBorelSpace S]
    (ha : Measurable (fun x : S × S => x.1 + x.2)) (hn : Measurable (fun x : S => -x)) :
    Measurable (fun p : Packet S × Packet S => addPackets p.1 p.2) := by
  let r (i : ℕ × ℕ) (p : Packet S × Packet S) : Packet S :=
    (max i.1 i.2,
      stageMap S i.1 (max i.1 i.2) (Nat.le_max_left _ _) p.1.2 +
      stageMap S i.2 (max i.1 i.2) (Nat.le_max_right _ _) p.2.2)
  have h (i : ℕ × ℕ) : Measurable (r i) :=
    measurable_const.prodMk ((stageAdd_measurable ha).comp
      (((stageMap_measurable ha hn _).comp measurable_fst.snd).prodMk
        ((stageMap_measurable ha hn _).comp measurable_snd.snd)))
  exact measurable_countable_cases _ (measurable_fst.fst.prodMk measurable_snd.fst) r h

theorem hAdd_measurable {S : Type*} [AddCommGroup S] [MeasurableSpace S] [StandardBorelSpace S]
    (ha : Measurable (fun x : S × S => x.1 + x.2)) (hn : Measurable (fun x : S => -x)) :
    Measurable (fun p : H S × H S => p.1 + p.2) := by
  let e (x : H S) : Packet S := (normalEquiv x).val
  have he : Measurable e := measurable_subtype_coe.comp normalEquiv_measurable
  have h := (packetValue_measurable ha hn).comp ((addPackets_measurable ha hn).comp
    ((he.comp measurable_fst).prodMk (he.comp measurable_snd)))
  convert h using 1
  funext q
  change _ = packetValue (addPackets (e q.1) (e q.2))
  rw [addPackets_value,normalEquiv_value,normalEquiv_value]

theorem hNeg_measurable {S : Type*} [AddCommGroup S] [MeasurableSpace S] [StandardBorelSpace S]
    (ha : Measurable (fun x : S × S => x.1 + x.2)) (hn : Measurable (fun x : S => -x)) :
    Measurable (fun p : H S => -p) := by
  let e (x : H S) : Packet S := (normalEquiv x).val
  have he : Measurable e := measurable_subtype_coe.comp normalEquiv_measurable
  have h := (packetValue_measurable ha hn).comp
    ((measurable_fst.prodMk ((stageNeg_measurable hn).comp measurable_snd)).comp he)
  convert h using 1
  funext x
  change -x = fromStage S (e x).1 (-(e x).2)
  rw [map_neg]
  exact congrArg Neg.neg (normalEquiv_value x).symm

end
end InvariantsUniversality.SuccessiveRoots
#print axioms InvariantsUniversality.SuccessiveRoots.hAdd_measurable
#print axioms InvariantsUniversality.SuccessiveRoots.hNeg_measurable
