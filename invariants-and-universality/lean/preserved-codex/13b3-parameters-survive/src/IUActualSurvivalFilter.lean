import IUActualSurvivalBase

/-! Ordinal addresses for conditions. The enumeration may repeat a
condition at distinct indices. The two readings take place in an arbitrary
transitive model with Separation, using the same actual carrier and graph. -/

noncomputable section
namespace IU.CardinalFoundation.Survival
open IUActualGroundForcing ZFSet
universe u

variable {M : ZFSet.{u}} (P : InternalForcing M) (G : Set P.Conditions)
    {W : Arena.{u}} {d γ : Ordinal.{u}} {e τ t : ZFSet.{u}}

def Lists (d : Ordinal.{u}) (e : ZFSet.{u}) : Prop :=
  (∀ i ∈ d.toZFSet, ∃! p : P.Conditions, pair i p.val ∈ e) ∧
  (∀ p : P.Conditions, ∃ i ∈ d.toZFSet, pair i p.val ∈ e)

def indices (d : Ordinal.{u}) (e : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun i => ∃ p ∈ G, pair i p.val ∈ e) d.toZFSet

theorem indices_subset (d : Ordinal.{u}) (e : ZFSet.{u}) :
    indices P G d e ⊆ d.toZFSet := ZFSet.sep_subset

theorem read_indices (l : Lists P d e) (p : P.Conditions) :
    p ∈ G ↔ ∃ i ∈ d.toZFSet, i ∈ indices P G d e ∧ pair i p.val ∈ e := by
  constructor
  · intro hp
    obtain ⟨i, hi, h⟩ := l.2 p
    exact ⟨i, hi, mem_sep.mpr ⟨hi, p, hp, h⟩, h⟩
  · rintro ⟨i, hi, h, he⟩
    obtain ⟨q, hq, hq'⟩ := (mem_sep.mp h).2
    exact (l.1 i hi).unique hq' he ▸ hq

/-- The ordinal-address subset exists wherever the original filter is
available. This direction needs no enumeration law. -/
theorem indices_mem (S : Schemes W) (hc : P.carrier ∈ W.X)
    (hd : d.toZFSet ∈ W.X) (he : e ∈ W.X) (hg : filterSet P G ∈ W.X) :
    indices P G d e ∈ W.X := by
  let R (_ : Arena.{u}) := fun (v : Fin 3 → ZFSet.{u}) (i : ZFSet.{u}) =>
    ∃ p ∈ v 0, p ∈ v 1 ∧ pair i p ∈ v 2
  have dp : DP (I := Fin 3 ⊕ Fin 1) (fun U v =>
      R U (fun j => (v (.inl j)).val) (v (.inr 0)).val) := by
    have a := DF.var.{u} (I := Fin 3 ⊕ Fin 1)
    have p := DF.var.{u} (I := (Fin 3 ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
    unfold R
    apply DP.bex (a (.inl 0))
    exact (p.mem (a (.inl 1)).up).and (((a (.inr 0)).up.pair p).mem (a (.inl 2)).up)
  obtain ⟨D, hD, spec⟩ := S.separate (I := Fin 3)
    (fun U v => R U (fun j => (v j).val)) dp ![⟨_,hc⟩, ⟨_,hg⟩, ⟨_,he⟩] hd
  suffices D = indices P G d e from this ▸ hD
  refine ZFSet.ext fun i => ?_
  rw [indices, mem_sep]
  constructor
  · intro hi
    obtain ⟨h, p, hp, hpg, hpe⟩ := (spec i (W.tr.mem_trans hi hD)).mp hi
    exact ⟨h, ⟨p,hp⟩, (mem_filterSet P G ⟨p,hp⟩).mp hpg, hpe⟩
  · rintro ⟨hi, p, hp, hpe⟩
    exact (spec i (W.tr.mem_trans hi hd)).mpr
      ⟨hi, p.val, p.prop, (mem_filterSet P G p).mpr hp, hpe⟩

/-- Separate the selected conditions on the very same carrier. Total
coverage ensures none are omitted and functionality excludes false hits. -/
theorem filter_mem (S : Schemes W) (l : Lists P d e) (hc : P.carrier ∈ W.X)
    (hd : d.toZFSet ∈ W.X) (he : e ∈ W.X) (hi : indices P G d e ∈ W.X) :
    filterSet P G ∈ W.X := by
  let R (_ : Arena.{u}) := fun (v : Fin 3 → ZFSet.{u}) (p : ZFSet.{u}) =>
    ∃ i ∈ v 0, i ∈ v 1 ∧ pair i p ∈ v 2
  have dp : DP (I := Fin 3 ⊕ Fin 1) (fun U v =>
      R U (fun j => (v (.inl j)).val) (v (.inr 0)).val) := by
    have a := DF.var.{u} (I := Fin 3 ⊕ Fin 1)
    have i := DF.var.{u} (I := (Fin 3 ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
    unfold R
    apply DP.bex (a (.inl 0))
    exact (i.mem (a (.inl 1)).up).and ((i.pair (a (.inr 0)).up).mem (a (.inl 2)).up)
  obtain ⟨D, hD, spec⟩ := S.separate (I := Fin 3)
    (fun U v => R U (fun j => (v j).val)) dp ![⟨_,hd⟩, ⟨_,hi⟩, ⟨_,he⟩] hc
  suffices D = filterSet P G from this ▸ hD
  refine ZFSet.ext fun p => ?_
  constructor
  · intro hp
    obtain ⟨h, f⟩ := (spec p (W.tr.mem_trans hp hD)).mp hp
    exact (mem_filterSet P G ⟨p,h⟩).mpr ((read_indices P G l ⟨p,h⟩).mpr f)
  · intro hp
    obtain ⟨q,rfl⟩ := mem_range.mp hp
    exact (spec _ (W.tr.mem_trans q.val.prop hc)).mpr
      ⟨q.val.prop, (read_indices P G l q.val).mp q.prop⟩

/-- Unpack the original forcing and name data by transitivity alone. -/
theorem packed_parameters (tr : t.IsTransitive)
    (h : pair (pair P.carrier P.orderCode)
      (pair τ (pair γ.toZFSet (pair d.toZFSet e))) ∈ t) :
    P.carrier ∈ t ∧ P.orderCode ∈ t ∧ τ ∈ t ∧ γ.toZFSet ∈ t ∧ d.toZFSet ∈ t ∧ e ∈ t := by
  have split {a b : ZFSet.{u}} (ha : pair a b ∈ t) : a ∈ t ∧ b ∈ t := by
    have hab : ({a,b} : ZFSet) ∈ t := tr.mem_trans (mem_pair.mpr (.inr rfl)) ha
    exact ⟨tr.mem_trans (mem_pair.mpr (.inl rfl)) hab,
      tr.mem_trans (mem_pair.mpr (.inr rfl)) hab⟩
  obtain ⟨o, n⟩ := split h
  obtain ⟨a, b⟩ := split o
  obtain ⟨c, r⟩ := split n
  obtain ⟨f, g⟩ := split r
  exact ⟨a, b, c, f, split g⟩

end IU.CardinalFoundation.Survival
