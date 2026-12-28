import SharpGroundConstructibleClass
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 11000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

theorem sharp_eq_mask (V : ZFCModel.{0}) :
    V.mem (V.pair (sharpTag V 0) (sharpTag V 1)) (sharpLiteralMasks V) := by
  unfold sharpLiteralMasks
  apply (V.laws.union_spec _ _).mpr
  exact ⟨_,(V.laws.union_spec _ _).mpr ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),
    (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩

theorem sharp_mem_mask (V : ZFCModel.{0}) :
    V.mem (V.pair (sharpTag V 2) (sharpTag V 3)) (sharpLiteralMasks V) := by
  unfold sharpLiteralMasks
  apply (V.laws.union_spec _ _).mpr
  exact ⟨_,(V.laws.union_spec _ _).mpr ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),
    (V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,(V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩

theorem sharp_distinct_tags (V : ZFCModel.{0}) {a b : Nat} (hne : a ≠ b) :
    sharpTag V a ≠ sharpTag V b := by
  intro e
  rcases Nat.lt_or_gt_of_ne hne with p|p
  · exact not_self (e ▸ sharp_tag_lt V _ _ p)
  · exact not_self (e.symm ▸ sharp_tag_lt V _ _ p)

theorem sharp_atomic_tag_not_child (V : ZFCModel.{0}) {a : Nat} (ha : a < 5) :
    ¬ V.mem (sharpTag V a) (sharpChildrenTags V) := by
  intro h
  unfold sharpChildrenTags at h
  obtain ⟨x,hx,ha'⟩ := (V.laws.union_spec _ _).mp h
  rcases (V.laws.pair_spec _ _ _).mp hx with rfl|rfl
  · rcases (V.laws.pair_spec _ _ _).mp ha' with e|e
    · exact sharp_distinct_tags V (by omega) e
    · exact sharp_distinct_tags V (by omega) e
  · have e := ((V.laws.pair_spec _ _ _).mp ha').elim id id
    exact sharp_distinct_tags V (by omega) e

/-- A genuinely grammar-valid one-root atomic program, with all other
nodes false and a zero rank map. Inputs are literal checked tags and
positions, not externally supplied programs or satisfaction. -/
theorem sharp_atomic_root_program {P : V.obj} (p : V.Product V.omega V.omega P)
    (a b i j : Nat) (ha : a < 5) (hb : b < 5) (ab : a ≠ b)
    (mask : V.mem (V.pair (sharpTag V a) (sharpTag V b)) (sharpLiteralMasks V)) :
    ∃ e k, V.Map e V.omega (V.power P) ∧ V.Map k V.omega V.omega ∧
      sharpCodeGrammar V V.omega (sharpLiteralMasks V) e ∧
      sharpParserRanks V (sharpChildrenTags V) e k ∧
      ∀ t u v, V.mem t V.omega → V.mem u V.omega → V.mem v V.omega →
        (sharpTagAt V e t u v ↔ u = V.empty ∧
          ((t = sharpTag V a ∧ v = sharpTag V i) ∨ (t = sharpTag V b ∧ v = sharpTag V j))) := by
  let B := V.pair
    (V.ordered (sharpTag V a) (V.ordered V.empty (sharpTag V i)))
    (V.ordered (sharpTag V b) (V.ordered V.empty (sharpTag V j)))
  obtain ⟨e,em,read⟩ := sharp_old_padded_tables B (V.singleton V.empty) P p
  have eq (t u v : V.obj) (ht : V.mem t V.omega) (hu : V.mem u V.omega) (hv : V.mem v V.omega) :
      sharpTagAt V e t u v ↔ u = V.empty ∧
        ((t = sharpTag V a ∧ v = sharpTag V i) ∨ (t = sharpTag V b ∧ v = sharpTag V j)) := by
    rw [read _ _ _ ht hu hv]
    unfold sharpRecoveredTag
    rw [show V.mem u (V.singleton V.empty) ↔ u = V.empty from
      (V.laws.pair_spec _ _ _).trans (Iff.of_eq (or_self _))]
    apply and_congr_right
    intro rfl
    change V.mem _ (V.pair _ _) ↔ _
    rw [V.laws.pair_spec]
    constructor
    · rintro (h|h)
      · obtain ⟨tx,e⟩ := ordered_inj (M := V) h
        exact .inl ⟨tx,(ordered_inj (M := V) e).2⟩
      · obtain ⟨tx,e⟩ := ordered_inj (M := V) h
        exact .inr ⟨tx,(ordered_inj (M := V) e).2⟩
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact .inl rfl
      · exact .inr rfl
  obtain ⟨k,kr⟩ := V.relate V.omega V.omega (V.env V.empty) (fun s => s 1 = s 2) (by int16410)
  change V.Rel V.omega V.omega k (fun _ v => v = V.empty) at kr
  obtain ⟨km,_⟩ := kr.map (fun u _ => ⟨_,V.laws.infinity.1.1,rfl,fun _ _ q => q⟩)
  refine ⟨e,k,em,km,?_,?_,eq⟩
  · constructor
    · intro t u v w ht hv hw
      obtain ⟨_,hu,hv'⟩ := sharp_tag_index_range p em hv
      have hw' := (sharp_tag_index_range p em hw).2.2
      rcases ((eq _ _ _ ht hu hv').mp hv).2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        rcases ((eq _ _ _ ht hu hw').mp hw).2 with ⟨tx,wx⟩|⟨tx,wx⟩
      · exact wx.symm
      · exact (sharp_distinct_tags V ab tx).elim
      · exact (sharp_distinct_tags V (Ne.symm ab) tx).elim
      · exact wx.symm
    · intro u hu
      by_cases zero : u = V.empty
      · subst u
        refine ⟨_,mask,fun t ht => ?_⟩
        constructor
        · rintro ⟨v,read⟩
          have vω := (sharp_tag_index_range p em read).2.2
          apply (V.laws.pair_spec _ _ _).mpr
          exact (((eq _ _ _ ht hu vω).mp read).2).elim (fun e => .inl e.1) (fun e => .inr e.1)
        · intro h
          rcases (V.laws.pair_spec _ _ _).mp h with rfl|rfl
          · exact ⟨_,(eq _ _ _ ht hu (sharp_tag_natural V i)).mpr ⟨rfl,.inl ⟨rfl,rfl⟩⟩⟩
          · exact ⟨_,(eq _ _ _ ht hu (sharp_tag_natural V j)).mpr ⟨rfl,.inr ⟨rfl,rfl⟩⟩⟩
      · exact ⟨V.empty,sharp_empty_mask V,fun t ht =>
          ⟨fun ⟨v,read⟩ => (zero ((eq _ _ _ ht hu
            (sharp_tag_index_range p em read).2.2).mp read).1).elim,
            fun h => (V.laws.empty_spec _ h).elim⟩⟩
  · intro t u v ρ σ child read _ _
    obtain ⟨ht,hu,hv⟩ := sharp_tag_index_range p em read
    rcases ((eq _ _ _ ht hu hv).mp read).2 with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact (sharp_atomic_tag_not_child V ha child).elim
    · exact (sharp_atomic_tag_not_child V hb child).elim

end IU13B2.Dyadic.InternalTree.Loom
