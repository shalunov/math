module
public import TwoPositionAdaptiveStages
public import TwoPositionFiltration
public import TwoPositionColorAmalgamationJoin
public import StrongReflection

@[expose] public section
open scoped Cardinal
universe u

namespace IU.Root.TwoPosition.RecordBank
noncomputable section
open Classical
open FiniteIncidence ColorAmalgamation

def roleNum : Role LyrRole.{u} → ℕ
  | .original .new => 0
  | .original .prev => 1
  | .original .old => 2
  | .pin none => 3
  | .coding => 4
  | .pin (some n) => n + 5

theorem roleNum_inj : Function.Injective (roleNum : Role LyrRole.{u} → ℕ) := by
  intro x y h
  cases x with
  | original x => cases x <;> rcases y with ((_|_|_)|(_|_)|_) <;> simp [roleNum] at *
  | pin x => rcases x with (_|_) <;> rcases y with ((_|_|_)|(_|_)|_) <;> simp [roleNum] at * <;> omega
  | coding => rcases y with ((_|_|_)|(_|_)|_) <;> simp [roleNum] at *

theorem role_card_aleph0 : Cardinal.mk (Role LyrRole.{u}) ≤ ℵ₀ := by
  have he : Function.Injective (fun x : Role LyrRole.{u} => (⟨roleNum x⟩ : ULift.{u} ℕ)) :=
    fun _ _ h => roleNum_inj (congrArg ULift.down h)
  simpa using (Cardinal.mk_le_of_injective he)

variable {I : Type u} [LinearOrder I] (S : Scales I)

theorem σ_le_t (i : I) : σ S i ≤ S.t i := (σ_lt S i).le

theorem inf_code_budget (i : I) : ℵ₀ ≤ codeBudget S i := by
  cases h : S.predecessor i with
  | none => simpa [codeBudget,h] using inf_t S i
  | some j => simpa [codeBudget,h] using inf_t S j

theorem floor_le_budget {a : Cardinal.{u}} (hA : ∀ i, a ≤ S.t i) (i : I)
    (r : Role LyrRole.{u}) : a ≤ budget S a i r := by
  have hc : a ≤ codeBudget S i := by
    cases h : S.predecessor i with
    | none => simpa [codeBudget,h] using hA i
    | some j => simpa [codeBudget,h] using hA j
  rcases r with ((_|_|_)|_|_) <;> first | exact hA i | exact hc | exact le_max_left _ _

theorem budget_le_scale {a : Cardinal.{u}} (hA : ∀ i, a ≤ S.t i) (i : I)
    (r : Role LyrRole.{u}) : budget S a i r ≤ S.t i := by
  have hc := code_le_scale S i
  have hOld : max a (σ S (oldIndex S i)) ≤ S.t i :=
    max_le (hA i) ((sigma_mono S (oldIndex_le S i)).trans (σ_le_t S i))
  rcases r with ((_|_|_)|_|_) <;> first | exact le_rfl | exact hc | exact hOld

def rawBankOfLocal (α : Ordinal.{u}) {a : Cardinal.{u}}
    (ha : (2 : Cardinal.{u}) ^ (α.card + ℵ₀) < a)
    (hlocal : ∀ b, a ≤ b → b < ℵ_ α → StrongReflection.localNumber b = 1)
    (hA : ∀ i, a ≤ S.t i) (hS : ∀ i, S.t i < ℵ_ α) : RawBank S (ℵ_ α) a := by
  have h (i : I) : ∃ H : Colored (Role LyrRole.{u}),
      H.Universal (ℵ_ α) (S.t i) (budget S a i) := by
    obtain ⟨H,hH⟩ := uni_val_caps α ha hlocal
      (role_card_aleph0.trans (le_add_self : ℵ₀ ≤ α.card + ℵ₀))
      (budget S a i) (floor_le_budget S hA i)
      (fun r => (budget_le_scale S hA i r).trans_lt (hS i)) (S.t i) (hA i) (hS i)
    have he : (fun r => min (S.t i) (budget S a i r)) = budget S a i :=
      funext fun r => min_eq_right (budget_le_scale S hA i r)
    exact ⟨H,he ▸ hH⟩
  exact ⟨fun i => (h i).choose,fun i => (h i).choose_spec,hA⟩

theorem dec_label_lt {κ a : Cardinal.{u}} (B : RawBank S κ a) (hκ : 0 < κ)
    (i : I) (p : Carrier S B) : decLabel S B i p < κ := by
  unfold decLabel
  split <;> rename_i h
  · let x := h.choose
    have hr : raised ((rawFormat S B i).label x) = (B.H i).label x.val :=
      x.property.2.choose_spec
    have hle : (rawFormat S B i).label x ≤ raised ((rawFormat S B i).label x) := by
      unfold raised
      split
      · exact le_add_self
      · exact le_rfl
    exact hle.trans_lt (hr ▸ ((B.universal i).1.2.1 x.val).2)
  · exact hκ

open IU.ValencyUpper

def guestOfCapped [Nonempty I] {κ : Cardinal.{u}} (hκ : κ.IsSingular)
    (hS : ∀ i, S.t i < κ) (hcof : (⨆ i, S.t i) = κ) (X : CappedGraph κ) : Guest S := by
  let E := graphEnumeration X.val.graph κ X.val.cardVertsLe
  let F : TwoPositionFiltration.Scaled (κ := κ) S.t :=
    ⟨S.inf_ord,hκ,inf_t S,hS,S.strict,hcof⟩
  let entry := TwoPositionFiltration.entry E S.t F
  refine ⟨X.val.verts,X.val.graph,entry,?_,?_,?_⟩
  · intro i
    have he : {x | entry x ≤ i} = TwoPositionFiltration.layer E S.t i :=
      Set.ext fun _ => TwoPositionFiltration.entry_le_iff E S.t F i _
    have he' := congrArg (fun s : Set X.val.verts => Cardinal.mk s) he
    exact he'.trans_le (TwoPositionFiltration.initial_table_size E S.t F i)
  · intro i
    have he : {x | entry x < i} = TwoPositionFiltration.past E S.t i :=
      Set.ext fun _ => TwoPositionFiltration.older_iff E S.t F i _
    have he' := congrArg (fun s : Set X.val.verts => Cardinal.mk s) he
    exact he'.trans_le (TwoPositionFiltration.past_size E S.t (inf_t S) i)
  · intro x y he hl
    exact TwoPositionFiltration.forward_strict_sigma E S.t F he hl

theorem actual_capped_universal {κ a : Cardinal.{u}} [Nonempty I]
    (hκ : κ.IsSingular) (hS : ∀ i, S.t i < κ) (hcof : (⨆ i, S.t i) = κ)
    (B : RawBank S κ a) :
    ∃ H : CappedGraph κ, ∀ G : CappedGraph κ, UnrootedValMode false G.val H.val := by
  let L := receiver S B
  have hI : Cardinal.mk I ≤ κ := (S.inf_base (Classical.ofNonempty : I)).trans
    ((ν_lt_t S _).trans (hS _)).le
  apply normalized_universal_of_placements (tables S L) hκ.aleph0_le
    (exact_schedule_caps S L) (exact_size_caps S L hI (fun i => (hS i).le))
  · intro r
    exact dec_label_lt S B hκ.pos _ _
  · intro X
    let G := guestOfCapped S hκ hS hcof X
    let step (i) (h : History S L G i) := extend S B G h hκ.aleph0_le hS X.property
    exact ⟨itinerary S L G step,certifiedPlacement S L G step⟩

theorem global_one_of_host {κ : Cardinal.{u}} (H : CappedGraph κ)
    (hH : ∀ G : CappedGraph κ, UnrootedValMode false G.val H.val) :
    StrongReflection.cappedValencyNumber κ = 1 := by
  have hCover : StrongReflection.GlobalCappedCover κ 1 :=
    ⟨{H},(Cardinal.mk_singleton _).le,fun G => ⟨H,rfl,hH G⟩⟩
  apply le_antisymm
  · exact csInf_le (OrderBot.bddBelow _) (show 1 ∈ {q | StrongReflection.GlobalCappedCover κ q} from hCover)
  · obtain ⟨F,hF,hC⟩ := StrongReflection.cappedValency_at_number κ
    obtain ⟨x,hx,_⟩ := hC H
    have hNon : Nonempty F := ⟨⟨x,hx⟩⟩
    exact (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr hNon)).trans hF

theorem positive_from_exact_scales [Nonempty I] (α : Ordinal.{u}) {a : Cardinal.{u}}
    (hκ : (ℵ_ α).IsSingular) (ha : (2 : Cardinal.{u}) ^ (α.card + ℵ₀) < a)
    (hlocal : ∀ b, a ≤ b → b < ℵ_ α → StrongReflection.localNumber b = 1)
    (hA : ∀ i, a ≤ S.t i) (hS : ∀ i, S.t i < ℵ_ α) (hcof : (⨆ i, S.t i) = ℵ_ α) :
    StrongReflection.cappedValencyNumber (ℵ_ α) = 1 := by
  obtain ⟨H,hH⟩ := actual_capped_universal S hκ hS hcof (rawBankOfLocal S α ha hlocal hA hS)
  exact global_one_of_host H hH

#print axioms rawBankOfLocal
#print axioms actual_capped_universal
#print axioms positive_from_exact_scales

end
end IU.Root.TwoPosition.RecordBank

namespace IU.Root.TwoPosition.RecordBank
noncomputable section
open Classical

theorem cofinal_nat {κ : Cardinal.{u}} (hc : κ.ord.cof = ℵ₀) :
    ∃ c : ℕ → Cardinal.{u}, (∀ n, c n < κ) ∧ ∀ d < κ, ∃ n, d ≤ c n := by
  obtain ⟨T,hT,hcard⟩ := Order.exists_cof_eq κ.ord.ToType
  rw [Ordinal.cof_toType,hc] at hcard
  have hEq : Cardinal.mk (ULift.{u} ℕ) = Cardinal.mk T := by simp [hcard]
  let f : ULift.{u} ℕ ≃ T := Classical.choice (Cardinal.eq.mp hEq)
  let r (n : ℕ) := (Ordinal.ToType.toOrd (f ⟨n⟩).val).val
  refine ⟨fun n => (r n).card,fun n => Cardinal.lt_ord.mp (Ordinal.ToType.toOrd (f ⟨n⟩).val).property,?_⟩
  intro d hd
  let y : κ.ord.ToType := Ordinal.ToType.mk ⟨d.ord,Cardinal.ord_lt_ord.mpr hd⟩
  obtain ⟨z,hz,hy⟩ := hT y
  let k : ULift.{u} ℕ := f.symm ⟨z,hz⟩
  have hk : f ⟨k.down⟩ = ⟨z,hz⟩ := f.apply_symm_apply ⟨z,hz⟩
  have hr : d.ord ≤ r k.down := by
    have he : (Ordinal.ToType.toOrd y).val = d.ord :=
      congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _)
    rw [← he]
    have he' : r k.down = (Ordinal.ToType.toOrd z).val := by
      exact congrArg (fun v : T => (Ordinal.ToType.toOrd v.val).val) hk
    rw [he']
    exact Ordinal.ToType.mk.symm.monotone hy
  exact ⟨k.down,Cardinal.ord_le.mp hr⟩

def natBase (a : Cardinal.{u}) (c : ℕ → Cardinal.{u}) : ℕ → Cardinal.{u}
  | 0 => max a (c 0)
  | n+1 => max a (max (c (n+1)) (2 ^ natBase a c n))

theorem natBase_ge (a : Cardinal.{u}) (c : ℕ → Cardinal.{u}) (n : ℕ) :
    a ≤ natBase a c n ∧ c n ≤ natBase a c n := by
  cases n with
  | zero => exact ⟨le_max_left _ _,le_max_right _ _⟩
  | succ n => exact ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _)⟩

theorem natBase_lt {a κ : Cardinal.{u}} (c : ℕ → Cardinal.{u}) (hκ : κ.IsStrongLimit)
    (ha : a < κ) (hc : ∀ n, c n < κ) (n : ℕ) : natBase a c n < κ := by
  induction n with
  | zero => exact max_lt ha (hc 0)
  | succ n ih => exact max_lt ha (max_lt (hc _) (hκ.isStrongPrelimit ih))

theorem natPow_mono (a : Cardinal.{u}) (c : ℕ → Cardinal.{u}) :
    StrictMono (fun n => (2 : Cardinal.{u}) ^ natBase a c n) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact ((le_max_right (c (n+1)) (2 ^ natBase a c n)).trans (le_max_right a _)).trans_lt
    (Cardinal.cantor (natBase a c (n+1)))

theorem natPast_le (a : Cardinal.{u}) (c : ℕ → Cardinal.{u}) {j n : ℕ} (h : j < n) :
    (2 : Cardinal.{u}) ^ natBase a c j ≤ natBase a c n := by
  cases n with
  | zero => omega
  | succ n =>
    exact ((natPow_mono a c).monotone (Nat.lt_succ_iff.mp h)).trans
      ((le_max_right _ _).trans (le_max_right _ _))

def natScales (a : Cardinal.{u}) (c : ℕ → Cardinal.{u}) (ha : ℵ₀ ≤ a) :
    Scales (ULift.{u} ℕ) where
  t i := 2 ^ natBase a c i.down
  ν i := natBase a c i.down
  succ i := ⟨i.down+1⟩
  predecessor i := if i.down = 0 then none else some ⟨i.down-1⟩
  succ_gt := by intro i; change i.down < i.down+1; omega
  succ_noBetween := by intro i j h; change j.down < i.down+1 at h; change j.down ≤ i.down; omega
  pred_spec := by
    rintro ⟨i⟩ ⟨j⟩
    change (if i = 0 then none else some (⟨i-1⟩ : ULift.{u} ℕ)) = some ⟨j⟩ ↔
      (⟨j+1⟩ : ULift.{u} ℕ) = ⟨i⟩
    constructor
    · intro h
      split at h <;> try contradiction
      rename_i h'
      have e := congrArg ULift.down (Option.some.inj h)
      apply ULift.ext
      change j+1 = i
      change i-1 = j at e
      omega
    · intro h
      have e : j+1 = i := congrArg ULift.down h
      have hz : i ≠ 0 := by omega
      rw [ite_eq_right hz]
      apply congrArg some
      apply ULift.ext
      change i-1 = j
      omega
  inf_index := by simp
  inf_base := fun i => by simpa using ha.trans ((natBase_ge a c i.down).1)
  t_eq := fun _ => rfl
  inf_ord := by
    exact InvImage.wf (f := fun x : ULift.{u} ℕ => x.down) Nat.lt_wfRel.wf
  strict := fun _ _ h => natPow_mono a c h
  prior_base := fun i => ciSup_le' fun j => natPast_le a c j.property
  accum := by
    intro i ex hn
    obtain ⟨j,hj⟩ := ex
    change j.down < i.down at hj
    have hi : i.down ≠ 0 := by omega
    simp [hi] at hn

theorem natScales_gt_floor (a : Cardinal.{u}) (c : ℕ → Cardinal.{u}) (ha : ℵ₀ ≤ a) (i : ULift.{u} ℕ) :
    a ≤ (natScales a c ha).t i :=
  (natBase_ge a c i.down).1.trans (Cardinal.cantor _).le

theorem natScales_below {a κ : Cardinal.{u}} (c : ℕ → Cardinal.{u}) (ha : ℵ₀ ≤ a) (hA : a < κ)
    (hκ : κ.IsStrongLimit) (hc : ∀ n, c n < κ) (i : ULift.{u} ℕ) :
    (natScales a c ha).t i < κ := hκ.isStrongPrelimit (natBase_lt c hκ hA hc i.down)

theorem natScales_cofinal {a κ : Cardinal.{u}} (c : ℕ → Cardinal.{u}) (ha : ℵ₀ ≤ a) (hA : a < κ)
    (hκ : κ.IsStrongLimit) (hc : ∀ n, c n < κ) (hd : ∀ d < κ, ∃ n, d ≤ c n) :
    (⨆ i, (natScales a c ha).t i) = κ := by
  apply le_antisymm (ciSup_le' fun i => (natScales_below c ha hA hκ hc i).le)
  by_contra! hn
  obtain ⟨n,hle⟩ := hd _ hn
  have he : (⨆ i, (natScales a c ha).t i) < (natScales a c ha).t ⟨n⟩ :=
    (hle.trans (natBase_ge a c n).2).trans_lt (Cardinal.cantor _)
  exact he.not_ge (le_ciSup (f := fun i : ULift.{u} ℕ => (natScales a c ha).t i) Cardinal.bddAbove_of_small ⟨n⟩)

#print axioms natScales_cofinal

end
end IU.Root.TwoPosition.RecordBank

namespace IU.Root.TwoPosition.RecordBank
noncomputable section
open Classical

def EventuallyLocal (κ : Cardinal.{u}) : Prop :=
  ∃ d < κ, ∀ b, d ≤ b → b < κ → StrongReflection.localNumber b = 1

theorem elevation (α : Ordinal.{u}) (hκ : (ℵ_ α).IsStrongLimit)
    (hχ : α.card + ℵ₀ < ℵ_ α) {d : Cardinal.{u}} (hd : d < ℵ_ α) :
    ∃ a : Cardinal.{u}, d ≤ a ∧ (2 : Cardinal.{u}) ^ (α.card + ℵ₀) < a ∧ a < ℵ_ α := by
  let b := max d ((2 : Cardinal.{u}) ^ (α.card + ℵ₀))
  have hb : b < ℵ_ α := max_lt hd (hκ.isStrongPrelimit hχ)
  exact ⟨Order.succ b,(le_max_left _ _).trans (Order.le_succ b),
    (le_max_right _ _).trans_lt (Order.lt_succ b),hκ.isSuccLimit.succ_lt hb⟩

theorem inf_floor (α : Ordinal.{u}) {a : Cardinal.{u}}
    (ha : (2 : Cardinal.{u}) ^ (α.card + ℵ₀) < a) : ℵ₀ ≤ a :=
  ((le_add_self : ℵ₀ ≤ α.card + ℵ₀).trans (Cardinal.cantor _).le).trans ha.le

/-- Exact countable-cofinality equivalence of Edition VIII Theorem 17.5.2. -/
theorem uni_val_D_omega (α : Ordinal.{u}) (hs : (ℵ_ α).IsSingular)
    (hκ : (ℵ_ α).IsStrongLimit) (hχ : α.card + ℵ₀ < ℵ_ α)
    (hω : (ℵ_ α).ord.cof = ℵ₀) :
    StrongReflection.cappedValencyNumber (ℵ_ α) = 1 ↔ EventuallyLocal (ℵ_ α) := by
  refine ⟨StrongReflection.uni_val_strongreflection hs,?_⟩
  rintro ⟨d,hd,hlocal⟩
  obtain ⟨a,hda,ha,haκ⟩ := elevation α hκ hχ hd
  obtain ⟨c,hc,hcof⟩ := cofinal_nat hω
  let S := natScales a c (inf_floor α ha)
  exact positive_from_exact_scales S α hs ha
    (fun b hab hbκ => hlocal b (hda.trans hab) hbκ)
    (natScales_gt_floor a c (inf_floor α ha))
    (natScales_below c (inf_floor α ha) haκ hκ hc)
    (natScales_cofinal c (inf_floor α ha) haκ hκ hc hcof)

#print axioms uni_val_D_omega

end
end IU.Root.TwoPosition.RecordBank

namespace IU.Root.TwoPosition.RecordBank
noncomputable section
open Classical

variable {I : Type u} [LinearOrder I] (S : Scales I)

abbrev Tail (b : I) := {i : I // b ≤ i}

def tailPred (b : I) (i : Tail b) : Option (Tail b) :=
  match S.predecessor i.val with
  | none => none
  | some j => if h : b ≤ j then some ⟨j,h⟩ else none

def tailSucc (b : I) (i : Tail b) : Tail b :=
  ⟨S.succ i.val,i.property.trans (S.succ_gt i.val).le⟩

theorem tailPred_spec {b : I} {i j : Tail b} :
    tailPred S b i = some j ↔ tailSucc S b j = i := by
  constructor
  · intro h
    unfold tailPred at h
    cases hh : S.predecessor i.val with
    | none => simp [hh] at h
    | some k =>
      by_cases hk : b ≤ k
      · simp only [hh,dite_eq_left hk] at h
        have he : k = j.val := congrArg (fun z : Tail b => z.val) (Option.some.inj h)
        exact Subtype.ext (S.pred_spec.mp (he ▸ hh))
      · simp [hh,hk] at h
  · intro h
    have he : S.succ j.val = i.val := congrArg (fun z : Tail b => z.val) h
    unfold tailPred
    simp [S.pred_spec.mpr he,j.property]

theorem tail_sigma_eq {b : I} (i : Tail b) (h : ∃ j : Tail b, j < i) :
    (⨆ j : {k : Tail b // k < i}, S.t j.val.val) = σ S i.val := by
  apply le_antisymm
  · exact ciSup_le' (fun j : {k : Tail b // k < i} => t_le_σ S j.property)
  · obtain ⟨j,hj⟩ := h
    have hb : b < i.val := j.property.trans_lt hj
    apply ciSup_le'
    intro k
    by_cases hk : b ≤ k.val
    · exact le_ciSup (f := fun l : {p : Tail b // p < i} => S.t l.val.val) Cardinal.bddAbove_of_small
        (⟨⟨k.val,hk⟩,k.property⟩ : {p : Tail b // p < i})
    · exact (S.strict.monotone (le_of_not_ge hk)).trans
        (le_ciSup (f := fun l : {p : Tail b // p < i} => S.t l.val.val) Cardinal.bddAbove_of_small
          (⟨⟨b,le_rfl⟩,hb⟩ : {p : Tail b // p < i}))

include S in
theorem tail_inf (b : I) : ℵ₀ ≤ Cardinal.mk (Tail b) := by
  let f : ℕ → Tail b := fun n => (tailSucc S b)^[n] ⟨b,le_rfl⟩
  have hf : StrictMono f := by
    apply strictMono_nat_of_lt_succ
    intro n
    change f n < f (n+1)
    simp only [f,Function.iterate_succ_apply']
    exact S.succ_gt _
  have he : Function.Injective (fun n : ULift.{u} ℕ => f n.down) :=
    fun _ _ h => ULift.ext (hf.injective h)
  simpa using Cardinal.mk_le_of_injective he

def tailScales (b : I) : Scales (Tail b) where
  t := fun i => S.t i.val
  ν := fun i => S.ν i.val
  succ := tailSucc S b
  predecessor := tailPred S b
  succ_gt := fun i => S.succ_gt i.val
  succ_noBetween := fun i j h => S.succ_noBetween i.val j.val h
  pred_spec := tailPred_spec S
  inf_index := tail_inf S b
  inf_base := fun i => (Cardinal.mk_subtype_le _).trans (S.inf_base i.val)
  t_eq := fun _ => S.t_eq _
  inf_ord := InvImage.wf (f := Subtype.val) S.inf_ord
  strict := fun _ _ h => S.strict h
  prior_base := fun i => (ciSup_le' fun j : {k : Tail b // k < i} =>
    t_le_σ S j.property).trans (S.prior_base i.val)
  accum := by
    intro i hp hn
    have hσ := tail_sigma_eq S i hp
    rw [hσ]
    apply S.accum i.val
    · obtain ⟨j,hj⟩ := hp
      exact ⟨j.val,hj⟩
    · cases he : S.predecessor i.val with
      | none => rfl
      | some j =>
        obtain ⟨k,hk⟩ := hp
        have hs : S.succ j = i.val := S.pred_spec.mp he
        have hle : b ≤ j := k.property.trans (S.succ_noBetween j k.val (hs ▸ hk))
        have hh : tailPred S b i = some ⟨j,hle⟩ := by simp [tailPred,he,hle]
        exact (Option.some_ne_none _ (hh.symm.trans hn)).elim

theorem tail_cofinal (b : I) {κ : Cardinal.{u}} (hcof : (⨆ i, S.t i) = κ) :
    (⨆ i : Tail b, (tailScales S b).t i) = κ := by
  apply le_antisymm
  · exact ciSup_le' (fun i : Tail b =>
      (le_ciSup (f := S.t) Cardinal.bddAbove_of_small i.val).trans_eq hcof)
  · rw [← hcof]
    apply ciSup_le'
    intro i
    let j : Tail b := ⟨max i b,le_max_right _ _⟩
    exact (S.strict.monotone (le_max_left i b)).trans
      (le_ciSup (f := (tailScales S b).t) Cardinal.bddAbove_of_small j)

theorem uni_val_D_from_accumulation_scales (α : Ordinal.{u}) (hs : (ℵ_ α).IsSingular)
    (hκ : (ℵ_ α).IsStrongLimit) (hχ : α.card + ℵ₀ < ℵ_ α)
    (ht : ∀ i, S.t i < ℵ_ α) (hcof : (⨆ i, S.t i) = ℵ_ α) :
    StrongReflection.cappedValencyNumber (ℵ_ α) = 1 ↔ EventuallyLocal (ℵ_ α) := by
  refine ⟨StrongReflection.uni_val_strongreflection hs,?_⟩
  rintro ⟨d,hd,hlocal⟩
  obtain ⟨a,hda,ha,haκ⟩ := elevation α hκ hχ hd
  obtain ⟨b,hb⟩ := exists_lt_of_lt_ciSup' (f := S.t) (haκ.trans_eq hcof.symm)
  let : Nonempty (Tail b) := ⟨⟨b,le_rfl⟩⟩
  exact positive_from_exact_scales (tailScales S b) α hs ha
    (fun v hav hv => hlocal v (hda.trans hav) hv)
    (fun i => hb.le.trans (S.strict.monotone i.property))
    (fun i => ht i.val)
    (tail_cofinal S b hcof)

#print axioms tailScales
#print axioms uni_val_D_from_accumulation_scales

end
end IU.Root.TwoPosition.RecordBank

namespace IU.Root.TwoPosition.RecordBank
noncomputable section
open Classical

abbrev CofIndex (δ : Cardinal.{u}) := δ.ord.ToType

def idx {δ : Cardinal.{u}} (i : CofIndex δ) : Ordinal.{u} := (Ordinal.ToType.toOrd i).val

theorem idx_lt {δ : Cardinal.{u}} (i : CofIndex δ) : idx i < δ.ord :=
  (Ordinal.ToType.toOrd i).property

theorem idx_strict {δ : Cardinal.{u}} : StrictMono (idx (δ := δ)) :=
  fun _ _ h => Ordinal.ToType.mk.symm.strictMono h

def idxZero {δ : Cardinal.{u}} (hδ : ℵ₀ ≤ δ) : CofIndex δ :=
  Ordinal.ToType.mk ⟨0,(Cardinal.isSuccLimit_ord hδ).pos⟩

theorem idxZero_eq {δ : Cardinal.{u}} (hδ : ℵ₀ ≤ δ) : idx (idxZero hδ) = 0 := by
  exact congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _)

def idxNext {δ : Cardinal.{u}} (hδ : ℵ₀ ≤ δ) (i : CofIndex δ) : CofIndex δ :=
  Ordinal.ToType.mk ⟨Order.succ (idx i),(Cardinal.isSuccLimit_ord hδ).succ_lt (idx_lt i)⟩

theorem idxNext_eq {δ : Cardinal.{u}} (hδ : ℵ₀ ≤ δ) (i : CofIndex δ) :
    idx (idxNext hδ i) = Order.succ (idx i) :=
  congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _)

theorem idxNext_inj {δ : Cardinal.{u}} (hδ : ℵ₀ ≤ δ) : Function.Injective (idxNext hδ) := by
  intro i j h
  have he := congrArg (idx (δ := δ)) h
  rw [idxNext_eq,idxNext_eq] at he
  apply (idx_strict (δ := δ)).injective
  exact Order.succ_injective he

def idxPred {δ : Cardinal.{u}} (hδ : ℵ₀ ≤ δ) (i : CofIndex δ) : Option (CofIndex δ) :=
  if h : ∃ j, idxNext hδ j = i then some h.choose else none

theorem idxPred_spec {δ : Cardinal.{u}} (hδ : ℵ₀ ≤ δ) {i j : CofIndex δ} :
    idxPred hδ i = some j ↔ idxNext hδ j = i := by
  unfold idxPred
  split <;> rename_i h
  · constructor
    · intro hh
      exact (Option.some.inj hh) ▸ h.choose_spec
    · intro hh
      exact congrArg some (idxNext_inj hδ (h.choose_spec.trans hh.symm))
  · constructor
    · intro e
      contradiction
    · exact fun e => (h ⟨j,e⟩).elim

theorem idxPred_limit {δ : Cardinal.{u}} (hδ : ℵ₀ ≤ δ) {i : CofIndex δ}
    (hi : ∃ j, j < i) (hp : idxPred hδ i = none) : Order.IsSuccLimit (idx i) := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit (idx i) with hz|⟨j,hj⟩|hk
  · obtain ⟨j,hj⟩ := hi
    exact (not_lt_zero (idx_strict hj |>.trans_eq hz)).elim
  · have hj' : j < δ.ord := (Order.lt_succ j).trans (hj ▸ idx_lt i)
    let k : CofIndex δ := Ordinal.ToType.mk ⟨j,hj'⟩
    have hk : idx k = j := congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply _)
    have eq : idxNext hδ k = i := idx_strict.injective ((idxNext_eq _ _).trans (hk ▸ hj))
    exact (Option.some_ne_none k ((idxPred_spec hδ).mpr eq |>.symm.trans hp)).elim
  · exact hk

abbrev ScaleIndex (α : Ordinal.{u}) := CofIndex ((ℵ_ α).ord.cof)

theorem cof_scale_inf (α : Ordinal.{u}) (h : (ℵ_ α).IsSingular) :
    ℵ₀ ≤ (ℵ_ α).ord.cof :=
  Ordinal.aleph0_le_cof_iff.mpr (Ordinal.one_lt_cof_iff.mpr (Cardinal.isSuccLimit_ord h.aleph0_le))

theorem cof_scale_le_chi (α : Ordinal.{u}) (h : (ℵ_ α).IsSingular) :
    (ℵ_ α).ord.cof ≤ α.card + ℵ₀ := by
  rw [Cardinal.ord_aleph,Ordinal.cof_omega (Cardinal.isSingular_aleph_iff.mp h).1]
  exact (Ordinal.cof_le_card α).trans le_self_add

structure PrintedScales (α : Ordinal.{u}) (h : (ℵ_ α).IsSingular) where
  ν : ScaleIndex α → Cardinal.{u}
  start : α.card + ℵ₀ < ν (idxZero (cof_scale_inf α h))
  below : ∀ i, (2 : Cardinal.{u}) ^ ν i < ℵ_ α
  strict : StrictMono fun i => (2 : Cardinal.{u}) ^ ν i
  cofinal : (⨆ i, (2 : Cardinal.{u}) ^ ν i) = ℵ_ α
  prior : ∀ i, (⨆ j : {j // j < i}, (2 : Cardinal.{u}) ^ ν j.val) ≤ ν i
  accumulation : ∀ i, Order.IsSuccLimit (idx i) →
    (2 : Cardinal.{u}) ^ (⨆ j : {j // j < i}, (2 : Cardinal.{u}) ^ ν j.val) =
      Order.succ (⨆ j : {j // j < i}, (2 : Cardinal.{u}) ^ ν j.val)

variable {α : Ordinal.{u}} {hs : (ℵ_ α).IsSingular} (W : PrintedScales α hs)

def fromPrinted : Scales (ScaleIndex α) where
  t i := 2 ^ W.ν i
  ν := W.ν
  succ := idxNext (cof_scale_inf α hs)
  predecessor := idxPred (cof_scale_inf α hs)
  succ_gt := by
    intro i
    apply idx_strict.lt_iff_lt.mp
    rw [idxNext_eq]
    exact Order.lt_succ _
  succ_noBetween := by
    intro i j h
    apply idx_strict.le_iff_le.mp
    exact Order.le_of_lt_succ ((idx_strict h).trans_eq (idxNext_eq _ _))
  pred_spec := idxPred_spec _
  inf_index := (Cardinal.mk_ord_toType _).trans_ge (cof_scale_inf α hs)
  inf_base := by
    intro i
    rw [Cardinal.mk_ord_toType]
    let z := idxZero (cof_scale_inf α hs)
    by_cases he : i = z
    · exact he.symm ▸ ((cof_scale_le_chi α hs).trans W.start.le)
    · have hzi : z < i := by
        apply idx_strict.lt_iff_lt.mp
        have hz : idx z = 0 := idxZero_eq _
        rw [hz]
        exact lt_of_le_of_ne zero_le (fun he' => he (idx_strict.injective (he'.symm.trans hz.symm))) 
      exact ((cof_scale_le_chi α hs).trans W.start.le).trans
        ((Cardinal.cantor _).le.trans ((le_ciSup
          (f := fun j : {j // j < i} => (2 : Cardinal.{u}) ^ W.ν j.val)
          Cardinal.bddAbove_of_small ⟨z,hzi⟩).trans (W.prior i)))
  t_eq := fun _ => rfl
  inf_ord := wellFounded_lt
  strict := W.strict
  prior_base := W.prior
  accum := fun _ hi hp => W.accumulation _ (idxPred_limit _ hi hp)

include W in
/-- The literal accumulation hypothesis of Edition VIII Theorem 17.5.2. -/
theorem uni_val_D_accumulation (hκ : (ℵ_ α).IsStrongLimit)
    (hχ : α.card + ℵ₀ < ℵ_ α) :
    StrongReflection.cappedValencyNumber (ℵ_ α) = 1 ↔ EventuallyLocal (ℵ_ α) :=
  uni_val_D_from_accumulation_scales (fromPrinted W) α hs hκ hχ W.below W.cofinal

#print axioms uni_val_D_accumulation

end
end IU.Root.TwoPosition.RecordBank
