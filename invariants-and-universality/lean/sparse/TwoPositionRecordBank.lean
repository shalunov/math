module
public import TwoPositionReconstruction

@[expose] public section
open scoped Cardinal
universe u

open scoped Cardinal
namespace IU.Root.TwoPosition.RecordBank
noncomputable section

variable {I : Type u} [LinearOrder I]

structure Scales (I : Type u) [LinearOrder I] where
  t : I → Cardinal.{u}
  ν : I → Cardinal.{u}
  succ : I → I
  predecessor : I → Option I
  succ_gt : ∀ i, i < succ i
  succ_noBetween : ∀ i j, j < succ i → j ≤ i
  pred_spec : ∀ {i j}, predecessor i = some j ↔ succ j = i
  inf_index : ℵ₀ ≤ Cardinal.mk I
  inf_base : ∀ i, Cardinal.mk I ≤ ν i
  t_eq : ∀ i, t i = 2 ^ ν i
  inf_ord : WellFounded ((· < ·) : I → I → Prop)
  strict : StrictMono t
  prior_base : ∀ i, (⨆ j : {j // j < i}, t j.val) ≤ ν i
  accum : ∀ i, (∃ j, j < i) → predecessor i = none →
    (2 : Cardinal.{u}) ^ (⨆ j : {j // j < i}, t j.val) =
      Order.succ (⨆ j : {j // j < i}, t j.val)

variable (S : Scales I)

def σ (i : I) : Cardinal.{u} := ⨆ j : {j // j < i}, S.t j.val

theorem inf_ν (i : I) : ℵ₀ ≤ S.ν i := S.inf_index.trans (S.inf_base i)

theorem ν_lt_t (i : I) : S.ν i < S.t i := (Cardinal.cantor _).trans_eq (S.t_eq i).symm

theorem inf_t (i : I) : ℵ₀ ≤ S.t i := (inf_ν S i).trans (ν_lt_t S i).le

theorem t_le_σ {j i : I} (h : j < i) : S.t j ≤ σ S i :=
  le_ciSup (f := fun a : {j // j < i} => S.t a.val) Cardinal.bddAbove_of_small ⟨j,h⟩

theorem σ_succ (j : I) : σ S (S.succ j) = S.t j := by
  apply le_antisymm
  · exact ciSup_le' (fun k : {i // i < S.succ j} => S.strict.monotone (S.succ_noBetween j k.val k.property))
  · exact t_le_σ S (S.succ_gt j)

theorem index_le_σ {i : I} (h : ∃ j, j < i) : Cardinal.mk I ≤ σ S i := by
  obtain ⟨j,hj⟩ := h
  exact (S.inf_base j).trans ((ν_lt_t S j).le.trans (t_le_σ S hj))

theorem inf_σ {i : I} (h : ∃ j, j < i) : ℵ₀ ≤ σ S i :=
  S.inf_index.trans (index_le_σ S h)

abbrev Id (i : I) := (S.t i).out

abbrev PastId (i : I) := Σ j : {j // j < i}, Id S j.val

theorem pastId_le (i : I) : Cardinal.mk (PastId S i) ≤ σ S i := by
  by_cases hh : ∃ j, j < i
  · rw [Cardinal.mk_sigma]
    apply (Cardinal.sum_le_sum _ _ (fun j => ?_)).trans
    · rw [Cardinal.sum_const']
      exact (mul_le_mul' ((Cardinal.mk_subtype_le _).trans (index_le_σ S hh)) le_rfl).trans_eq
        (Cardinal.mul_eq_self (inf_σ S hh))
    · exact (Cardinal.mk_out _).le.trans (t_le_σ S j.property)
  · let : IsEmpty ({j : I // j < i}) := ⟨fun j => hh ⟨j.val,j.property⟩⟩
    have hEmpty : IsEmpty (PastId S i) := ⟨fun x => isEmptyElim x.1⟩
    rw [Cardinal.mk_eq_zero (PastId S i)]
    exact zero_le

theorem arithmetic_cap (j : I) : (S.t j) ^ S.ν j = S.t j := by
  rw [S.t_eq j,← Cardinal.power_mul,Cardinal.mul_eq_self (inf_ν S j)]

end
end IU.Root.TwoPosition.RecordBank

namespace IU.Root.TwoPosition.RecordBank
noncomputable section

variable {I : Type u} [LinearOrder I] (S : Scales I)

def OlderAt (i : I) := {j : I // j < i ∧ ∀ k, S.predecessor i = some k → j < k}

abbrev OlderId (i : I) := Σ j : OlderAt S i, Id S j.val

def olderInPast (i : I) : OlderId S i ↪ PastId S i :=
  ⟨fun x => ⟨⟨x.1.val,x.1.property.1⟩,x.2⟩, by
    intro a b h
    cases a with
    | mk a x =>
      cases b with
      | mk b y =>
        have h₁ : a.val = b.val := congrArg (fun z : PastId S i => z.1.val) h
        have h₂ : a = b := Subtype.ext h₁
        subst b
        exact congrArg (fun z : Id S a.val => (⟨a,z⟩ : OlderId S i)) (eq_of_heq (Sigma.mk.inj_iff.mp h).2)⟩

def olderPred (i j : I) (h : S.predecessor i = some j) : OlderId S i ↪ PastId S j :=
  ⟨fun x => ⟨⟨x.1.val,x.1.property.2 j h⟩,x.2⟩, by
    intro a b he
    cases a with
    | mk a x =>
      cases b with
      | mk b y =>
        have h₁ : a.val = b.val := congrArg (fun z : PastId S j => z.1.val) he
        have h₂ : a = b := Subtype.ext h₁
        subst b
        exact congrArg (fun z : Id S a.val => (⟨a,z⟩ : OlderId S i)) (eq_of_heq (Sigma.mk.inj_iff.mp he).2)⟩

def Bit (i : I) := Σ j : {j : I // S.predecessor i = some j}, (S.ν j.val).out

def bitAtPred {i j : I} (h : S.predecessor i = some j) : (S.ν j).out ≃ Bit S i where
  toFun x := ⟨⟨j,h⟩,x⟩
  invFun x := cast (congrArg (fun j : I => (S.ν j).out)
    (Option.some.inj (x.1.property.symm.trans h))) x.2
  left_inv := by intro x; rfl
  right_inv := by
    rintro ⟨⟨k,hk⟩,x⟩
    have he : k = j := Option.some.inj (hk.symm.trans h)
    subst k
    rfl

theorem bit_card {i j : I} (h : S.predecessor i = some j) :
    Cardinal.mk (Bit S i) = S.ν j :=
  (Cardinal.mk_congr (bitAtPred S h)).symm.trans (Cardinal.mk_out _)

def Pinj (A B : Type u) :=
  { f : A → Option B // ∀ ⦃x y p⦄, f x = some p → f y = some p → x = y }

theorem pinj_le {A B : Type u} {c r : Cardinal.{u}} (hc : ℵ₀ ≤ c)
    (hA : Cardinal.mk A ≤ r) (hB : Cardinal.mk B ≤ c) :
    Cardinal.mk (Pinj A B) ≤ c ^ r := by
  apply (Cardinal.mk_subtype_le _).trans
  rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_option]
  have hb : Cardinal.mk B + 1 ≤ c := (add_le_add hB le_rfl).trans_eq (Cardinal.add_one_eq hc)
  exact (Cardinal.power_le_power_right hb).trans
    (Cardinal.power_le_power_left (Cardinal.aleph0_pos.trans_le hc).ne' hA)

theorem emb_le {A B : Type u} {c r : Cardinal.{u}} (hc : ℵ₀ ≤ c)
    (hA : Cardinal.mk A ≤ r) (hB : Cardinal.mk B ≤ c) :
    Cardinal.mk (A ↪ B) ≤ c ^ r := by
  apply (Cardinal.mk_le_of_injective Function.Embedding.coe_injective).trans
  rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id]
  exact (Cardinal.power_le_power_right hB).trans
    (Cardinal.power_le_power_left (Cardinal.aleph0_pos.trans_le hc).ne' hA)

structure Ports where
  old : I → Type u
  code : I → Type u
  old_le : ∀ i, Cardinal.mk (old i) ≤ σ S i
  code_le : ∀ {i j}, S.predecessor i = some j → Cardinal.mk (code i) ≤ S.t j

variable (P : Ports S)

abbrev Choice (i : I) := Pinj (OlderId S i) (P.old i) × (Bit S i ↪ P.code i)

theorem choice_succ {i j : I} (h : S.predecessor i = some j) :
    Cardinal.mk (Choice S P i) ≤ S.t j := by
  have hi : S.succ j = i := S.pred_spec.mp h
  have hOld : Cardinal.mk (OlderId S i) ≤ S.ν j :=
    (Cardinal.mk_le_of_injective (olderPred S i j h).injective).trans ((pastId_le S j).trans (S.prior_base j))
  have hB : Cardinal.mk (P.old i) ≤ S.t j := (P.old_le i).trans_eq (hi ▸ σ_succ S j)
  have hl := (pinj_le (inf_t S j) hOld hB).trans_eq (arithmetic_cap S j)
  have hr := (emb_le (inf_t S j) (bit_card S h).le (P.code_le h)).trans_eq (arithmetic_cap S j)
  rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
  exact (mul_le_mul' hl hr).trans_eq (Cardinal.mul_eq_self (inf_t S j))

theorem subsingleton_card {A : Type u} [Subsingleton A] : Cardinal.mk A ≤ 1 := by
  let f : A → ULift.{u} Unit := fun _ => ⟨()⟩
  simpa using (Cardinal.mk_le_of_injective (f := f) (fun x y _ => Subsingleton.elim x y))

theorem choice_noPred {i : I} (h : S.predecessor i = none) :
    Cardinal.mk (Choice S P i) ≤ 2 ^ σ S i := by
  have : IsEmpty (Bit S i) := ⟨fun ⟨j,_⟩ => by simpa [h] using j.property⟩
  have : Subsingleton (Bit S i ↪ P.code i) :=
    ⟨fun f g => Function.Embedding.ext fun x => isEmptyElim x⟩
  have hR : Cardinal.mk (Bit S i ↪ P.code i) ≤ 1 := subsingleton_card
  by_cases hh : ∃ j, j < i
  · have hS := inf_σ S hh
    have hA := (Cardinal.mk_le_of_injective (olderInPast S i).injective).trans (pastId_le S i)
    have hL := pinj_le hS hA (P.old_le i)
    have hPow : σ S i ^ σ S i ≤ (2 : Cardinal.{u}) ^ σ S i := by
      have he : ((2 : Cardinal.{u}) ^ σ S i) ^ σ S i = 2 ^ σ S i := by
        rw [← Cardinal.power_mul, Cardinal.mul_eq_self hS]
      exact (Cardinal.power_le_power_right (Cardinal.cantor (σ S i)).le).trans_eq he
    rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
    exact (mul_le_mul' (hL.trans hPow) hR).trans_eq (mul_one _)
  · have : IsEmpty (OlderId S i) := ⟨fun ⟨j,_⟩ => hh ⟨j.val,j.property.1⟩⟩
    have : Subsingleton (Pinj (OlderId S i) (P.old i)) :=
      ⟨fun f g => Subtype.ext (funext fun x => isEmptyElim x)⟩
    exact (subsingleton_card).trans (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.power_ne_zero _ two_ne_zero))

theorem σ_lt (i : I) : σ S i < S.t i :=
  (S.prior_base i).trans_lt (ν_lt_t S i)

theorem choice_le_t (i : I) : Cardinal.mk (Choice S P i) ≤ S.t i := by
  cases h : S.predecessor i with
  | none =>
    exact (choice_noPred S P h).trans ((Cardinal.power_le_power_left (by simp)
      (S.prior_base i)).trans_eq (S.t_eq i).symm)
  | some j =>
    have hi : S.succ j = i := S.pred_spec.mp h
    exact (choice_succ S P h).trans (S.strict (hi ▸ S.succ_gt j)).le

theorem choice_le_succ_sigma (i : I) :
    Cardinal.mk (Choice S P i) ≤ Order.succ (σ S i) := by
  cases h : S.predecessor i with
  | none =>
    by_cases hh : ∃ j, j < i
    · exact (choice_noPred S P h).trans_eq (S.accum i hh h)
    · have he : σ S i = 0 := by
        apply le_antisymm ?_ zero_le
        exact ciSup_le' fun (x : {j : I // j < i}) => (hh ⟨x.val,x.property⟩).elim
      simpa [he] using (choice_noPred S P h)
  | some j =>
    have hi : S.succ j = i := S.pred_spec.mp h
    exact (choice_succ S P h).trans ((hi ▸ σ_succ S j).symm.le.trans (Order.le_succ _))

structure Positions where
  first : I → Type u
  next : I → Type u
  ok : ∀ i, first i → next i → Prop
  first_card : ∀ i, Cardinal.mk (first i) ≤ S.t i
  next_card : ∀ i, Cardinal.mk (next i) ≤ S.t i

variable (A : Positions S)

abbrev Prefix (i : I) := Choice S P i × A.first i
abbrev Record (i : I) := {r : Prefix S P A i × A.next i // A.ok i r.1.2 r.2}

theorem prefix_le (i : I) : Cardinal.mk (Prefix S P A i) ≤ S.t i := by
  rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
  exact (mul_le_mul' (choice_le_t S P i) (A.first_card i)).trans_eq (Cardinal.mul_eq_self (inf_t S i))

theorem record_le (i : I) : Cardinal.mk (Record S P A i) ≤ S.t i := by
  apply (Cardinal.mk_subtype_le _).trans
  rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
  exact (mul_le_mul' (prefix_le S P A i) (A.next_card i)).trans_eq (Cardinal.mul_eq_self (inf_t S i))

def recordId (i : I) : Record S P A i ↪ Id S i :=
  Classical.choice ((Cardinal.le_def _ _).mp ((record_le S P A i).trans_eq (Cardinal.mk_out _).symm))

def prefixCode (i : I) : Prefix S P A i ↪ Set (S.ν i).out :=
  Classical.choice ((Cardinal.le_def _ _).mp ((prefix_le S P A i).trans_eq
    (by rw [Cardinal.mk_set,Cardinal.mk_out,S.t_eq])))

#print axioms choice_le_succ_sigma
#print axioms record_le
#print axioms prefixCode

end
end IU.Root.TwoPosition.RecordBank

namespace IU.Root.TwoPosition.RecordBank
noncomputable section
open Classical

variable {I : Type u} [LinearOrder I] (S : Scales I)

structure Local where
  U : Type u
  graph : I → SimpleGraph U
  label : I → U → Cardinal.{u}
  slot : I → U → U → ℕ
  new : I → Set U
  prev : I → Set U
  older : I → Set U
  code : I → Set U
  raw : I → U → U → Prop
  valency_le : ∀ i v, IU.Root.valency (graph i) v ≤ label i v
  slot_unique : ∀ {i v x y}, label i v < ℵ₀ → (graph i).Adj v x →
    (graph i).Adj v y → slot i v x = slot i v y → x = y
  prev_not_new : ∀ {i x}, x ∈ prev i → x ∉ new i
  older_not_new : ∀ {i x}, x ∈ older i → x ∉ new i
  older_not_prev : ∀ {i x}, x ∈ older i → x ∉ prev i
  new_cap : ∀ i, Cardinal.mk (new i) ≤ S.t i
  prev_cap : ∀ i, Cardinal.mk (prev (S.succ i)) ≤ S.t i
  older_cap : ∀ i, Cardinal.mk (older i) ≤ σ S i
  probe_cap : ∀ i, Cardinal.mk (older (S.succ i)) ≤ σ S i
  code_cap : ∀ {i j}, S.predecessor i = some j → Cardinal.mk (code i) ≤ S.t j

variable (L : Local S)

def ports : Ports S :=
  ⟨fun i => L.older i,fun i => L.code i,L.older_cap,L.code_cap⟩

def positions : Positions S :=
  ⟨fun i => L.new i,fun i => L.prev (S.succ i),
    fun i x y => L.label i x.val = L.label (S.succ i) y.val,L.new_cap,L.prev_cap⟩

abbrev AllRecords := Σ i, Record S (ports S L) (positions S L) i
abbrev AllChoices := Σ i, Choice S (ports S L) i

def first (r : AllRecords S L) : L.U := r.2.val.1.2.val
def second (r : AllRecords S L) : L.U := r.2.val.2.val
def common (r : AllRecords S L) : AllChoices S L := ⟨r.1,r.2.val.1.1⟩
def degree (r : AllRecords S L) : Cardinal.{u} := L.label r.1 (first S L r)

theorem second_label (r : AllRecords S L) :
    L.label (S.succ r.1) (second S L r) = degree S L r :=
  r.2.property.symm

theorem addr_inj :
    Function.Injective (fun r : AllRecords S L => (r.1,common S L r,first S L r,second S L r)) := by
  intro x y he
  have h₁ := congrArg (fun z : I × AllChoices S L × L.U × L.U => z.1) he
  have h₂ := congrArg (fun z : I × AllChoices S L × L.U × L.U => z.2.1) he
  have h₃ := congrArg (fun z : I × AllChoices S L × L.U × L.U => z.2.2.1) he
  have h₄ := congrArg (fun z : I × AllChoices S L × L.U × L.U => z.2.2.2) he
  rcases x with ⟨a,x⟩
  rcases y with ⟨b,y⟩
  change a = b at h₁
  subst b
  apply congrArg (fun z => (⟨a,z⟩ : AllRecords S L))
  apply Subtype.ext
  apply Prod.ext
  · apply Prod.ext
    · exact eq_of_heq (Sigma.mk.inj_iff.mp h₂).2
    · exact Subtype.ext h₃
  · exact Subtype.ext h₄

def oldKey {i : I} (r : AllRecords S L) (h : r.1 < i ∧
    ∀ j, S.predecessor i = some j → r.1 < j) : OlderId S i :=
  ⟨⟨r.1,h⟩,recordId S (ports S L) (positions S L) r.1 r.2⟩

theorem oldKey_inj {i : I} {x y : AllRecords S L}
    {hx : x.1 < i ∧ ∀ j, S.predecessor i = some j → x.1 < j}
    {hy : y.1 < i ∧ ∀ j, S.predecessor i = some j → y.1 < j}
    (he : oldKey S L x hx = oldKey S L y hy) : x = y := by
  have h := congrArg (fun k : OlderId S i => k.1.val) he
  rcases x with ⟨a,x⟩
  rcases y with ⟨b,y⟩
  change a = b at h
  subst b
  apply congrArg (fun z => (⟨a,z⟩ : AllRecords S L))
  apply (recordId S (ports S L) (positions S L) a).injective
  have e : (⟨⟨a,hx⟩,recordId S (ports S L) (positions S L) a x⟩ : OlderId S i) =
    ⟨⟨a,hy⟩,recordId S (ports S L) (positions S L) a y⟩ := he
  exact eq_of_heq (Sigma.mk.inj_iff.mp e).2

def row {i : I} (c : Choice S (ports S L) i) (v : L.U) : Set (Bit S i) :=
  {k | L.raw i v (c.2 k).val}

def signature {i : I} (r : AllRecords S L) (h : S.predecessor i = some r.1) :
    Set (Bit S i) :=
  (bitAtPred S h) '' (prefixCode S (ports S L) (positions S L) r.1 r.2.val.1)

def prevOK {i : I} (c : Choice S (ports S L) i) (r : AllRecords S L)
    (h : S.predecessor i = some r.1) : Prop :=
  S.t r.1 < degree S L r ∧ signature S L r h = row S L c (second S L r)

def fromEarlier {i : I} (c : Choice S (ports S L) i) (r : AllRecords S L)
    (h : r.1 < i ∧ ∀ j, S.predecessor i = some j → r.1 < j) : Option L.U :=
  match c.1.val (oldKey S L r h) with
  | some p => if L.label i p.val = degree S L r then some p.val else none
  | none => none

def read {i : I} (c : Choice S (ports S L) i) (r : AllRecords S L) : Option L.U :=
  if h : S.predecessor i = some r.1 then
    if prevOK S L c r h then some (second S L r) else none
  else if h' : r.1 < i ∧ ∀ j, S.predecessor i = some j → r.1 < j then
    fromEarlier S L c r h'
  else none

theorem fromEarlier_sound {i : I} {c : Choice S (ports S L) i} {r : AllRecords S L}
    {h : r.1 < i ∧ ∀ j, S.predecessor i = some j → r.1 < j}
    {v : L.U} (hr : fromEarlier S L c r h = some v) :
    ∃ p : L.older i, c.1.val (oldKey S L r h) = some p ∧ p.val = v ∧ L.label i v = degree S L r := by
  unfold fromEarlier at hr
  cases hh : c.1.val (oldKey S L r h) with
  | none => simp [hh] at hr
  | some p =>
    by_cases he : L.label i p.val = degree S L r
    · have hp : p.val = v := by simpa only [fromEarlier,hh,ite_eq_left he,Option.some.injEq] using hr
      exact ⟨p,rfl,hp,hp ▸ he⟩
    · simp [hh,he] at hr

theorem read_sound {i : I} {c : Choice S (ports S L) i} {r : AllRecords S L} {v : L.U}
    (h : read S L c r = some v) :
    (v ∈ L.prev i ∨ v ∈ L.older i) ∧ L.label i v = degree S L r := by
  unfold read at h
  split at h <;> rename_i hh
  · split at h <;> rename_i hv
    · have hv' := Option.some.inj h
      have hs : S.succ r.1 = i := S.pred_spec.mp hh
      exact ⟨Or.inl (hv' ▸ (hs ▸ r.2.val.2.property)), hv' ▸ (hs ▸ second_label S L r)⟩
    · contradiction
  · split at h <;> rename_i he
    · obtain ⟨p,_,hp,hlab⟩ := fromEarlier_sound S L h
      exact ⟨Or.inr (hp ▸ p.property),hlab⟩
    · contradiction

theorem prev_unique {i : I} {c : Choice S (ports S L) i} {x y : AllRecords S L}
    (hx : S.predecessor i = some x.1) (hy : S.predecessor i = some y.1)
    (hX : prevOK S L c x hx) (hY : prevOK S L c y hy)
    (he : second S L x = second S L y) : x = y := by
  have e : x.1 = y.1 := Option.some.inj (hx.symm.trans hy)
  have hSig := hX.2.trans ((congrArg (row S L c) he).trans hY.2.symm)
  rcases x with ⟨j,x⟩
  rcases y with ⟨k,y⟩
  change j = k at e
  subst k
  apply congrArg (fun z => (⟨j,z⟩ : AllRecords S L))
  apply Subtype.ext
  apply Prod.ext ?_ (Subtype.ext he)
  apply (prefixCode S (ports S L) (positions S L) j).injective
  exact Set.image_injective.mpr (bitAtPred S hx).injective hSig

theorem read_unique {i : I} {c : Choice S (ports S L) i} {x y : AllRecords S L} {v : L.U}
    (hx : read S L c x = some v) (hy : read S L c y = some v) : x = y := by
  unfold read at hx hy
  split at hx <;> split at hy <;> rename_i hxx hyy
  · split at hx <;> split at hy <;> try contradiction
    rename_i hX hY
    exact prev_unique S L hxx hyy hX hY ((Option.some.inj hx).trans (Option.some.inj hy).symm)
  · split at hx <;> split at hy <;> try contradiction
    obtain ⟨p,_,hp,_⟩ := fromEarlier_sound S L hy
    have hv : v ∈ L.prev i := (Option.some.inj hx) ▸ ((S.pred_spec.mp hxx) ▸ x.2.val.2.property)
    exact (L.older_not_prev p.property (hp.symm ▸ hv)).elim
  · split at hx <;> split at hy <;> try contradiction
    obtain ⟨p,_,hp,_⟩ := fromEarlier_sound S L hx
    have hv : v ∈ L.prev i := (Option.some.inj hy) ▸ ((S.pred_spec.mp hyy) ▸ y.2.val.2.property)
    exact (L.older_not_prev p.property (hp.symm ▸ hv)).elim
  · split at hx <;> split at hy <;> try contradiction
    obtain ⟨p,hp,hpv,_⟩ := fromEarlier_sound S L hx
    obtain ⟨q,hq,hqv,_⟩ := fromEarlier_sound S L hy
    have he : p = q := Subtype.ext (hpv.trans hqv.symm)
    exact oldKey_inj S L (c.1.property hp (he.symm ▸ hq))

#print axioms addr_inj
#print axioms read_sound
#print axioms read_unique

end
end IU.Root.TwoPosition.RecordBank

namespace IU.Root.TwoPosition.RecordBank
noncomputable section
open Classical

variable {I : Type u} [LinearOrder I] (S : Scales I) (L : Local S)

def probe (i : I) : Set L.U := L.older (S.succ i)

def decoder (i : I) (c : AllChoices S L) (r : AllRecords S L) : Option L.U :=
  if h : c.1 = i then read S L (h ▸ c.2) r else none

theorem dec_sound {i : I} {c : AllChoices S L} {r : AllRecords S L} {v : L.U}
    (h : decoder S L i c r = some v) :
    (v ∈ L.prev i ∨ v ∈ L.older i) ∧ L.label i v = degree S L r := by
  unfold decoder at h
  split at h
  · exact read_sound S L h
  · contradiction

theorem dec_unique {i : I} {c : AllChoices S L} {x y : AllRecords S L} {v : L.U}
    (hx : decoder S L i c x = some v) (hy : decoder S L i c y = some v) : x = y := by
  by_cases h : c.1 = i
  · exact read_unique S L (by simpa [decoder,h] using hx) (by simpa [decoder,h] using hy)
  · simp [decoder,h] at hx

def tables : Tables I (AllRecords S L) (AllChoices S L) L.U where
  entry := Sigma.fst
  choice := common S L
  first := first S L
  second := second S L
  degree := degree S L
  left := L.graph
  right := L.graph ∘ S.succ
  labLeft := L.label
  labRight := L.label ∘ S.succ
  new := L.new
  oldProbe := probe S L
  bound := σ S
  readOld := decoder S L
  address_inj := addr_inj S L
  first_new := fun x => x.2.val.1.2.property
  left_label := fun _ => rfl
  right_label := second_label S L
  left_degree := L.valency_le
  right_degree := fun i => L.valency_le (S.succ i)
  old_not_new := fun _ h => (dec_sound S L h).1.elim L.prev_not_new L.older_not_new
  old_label := fun _ h => (dec_sound S L h).2
  old_unique := fun _ _ hx hy => dec_unique S L hx hy
  leftSlot := L.slot
  rightSlot := L.slot ∘ S.succ
  rightSlot_unique := L.slot_unique

theorem choicesAt_cap (i : I) : Cardinal.mk (ChoicesAt (tables S L) i) ≤
    Cardinal.mk (Choice S (ports S L) i) := by
  let f (c : ChoicesAt (tables S L) i) : Choice S (ports S L) i := by
    have eq : c.val.1 = i := by
      obtain ⟨r,hj,hr⟩ := c.property
      exact (congrArg Sigma.fst hr).symm ▸ hj
    exact eq ▸ c.val.2
  apply Cardinal.mk_le_of_injective (f := f)
  intro a b h
  apply Subtype.ext
  obtain ⟨r,hr,he⟩ := a.property
  obtain ⟨s,hs,hf⟩ := b.property
  rcases a with ⟨⟨j,p⟩,ha⟩
  rcases b with ⟨⟨k,q⟩,hb⟩
  have ep : j = i := (congrArg Sigma.fst he).symm.trans hr
  have eq : k = i := (congrArg Sigma.fst hf).symm.trans hs
  subst j
  subst k
  exact congrArg (fun z => Sigma.mk i z : Choice S (ports S L) i → AllChoices S L) h

theorem exact_schedule_caps : ScheduleCaps (tables S L) where
  stageCount := fun _ => index_le_σ S
  infinite := fun _ => inf_σ S
  choices := fun i => (choicesAt_cap S L i).trans (choice_le_succ_sigma S (ports S L) i)
  past := L.probe_cap

theorem firstImage_cap (i : I) :
    Cardinal.mk ((tables S L).first '' {x | (tables S L).entry x = i}) ≤ S.t i := by
  let f (x : (tables S L).first '' {x | (tables S L).entry x = i}) : L.new i :=
    ⟨x.val, by obtain ⟨r,hr,hx⟩ := x.property
               exact hx ▸ (hr ▸ r.2.val.1.2.property)⟩
  exact (Cardinal.mk_le_of_injective (f := f)
    (fun _ _ h => Subtype.ext (congrArg (fun z : L.new i => z.val) h))).trans (L.new_cap i)

theorem secondImage_cap (i : I) :
    Cardinal.mk ((tables S L).second '' {x | (tables S L).entry x = i}) ≤ S.t i := by
  let f (x : (tables S L).second '' {x | (tables S L).entry x = i}) : L.prev (S.succ i) :=
    ⟨x.val, by obtain ⟨r,hr,hx⟩ := x.property
               exact hx ▸ (hr ▸ r.2.val.2.property)⟩
  exact (Cardinal.mk_le_of_injective (f := f)
    (fun _ _ h => Subtype.ext (congrArg (fun z : L.prev (S.succ i) => z.val) h))).trans (L.prev_cap i)

def exact_size_caps {κ : Cardinal.{u}} (hI : Cardinal.mk I ≤ κ) (ht : ∀ i, S.t i ≤ κ) :
    SizeCaps (tables S L) κ where
  scale := S.t
  index_le := hI
  scale_inf := inf_t S
  scale_le := ht
  choices_le := fun i => (choicesAt_cap S L i).trans (choice_le_t S (ports S L) i)
  first_le := firstImage_cap S L
  second_le := secondImage_cap S L

#print axioms exact_schedule_caps
#print axioms exact_size_caps

end
end IU.Root.TwoPosition.RecordBank
