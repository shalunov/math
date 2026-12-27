import IUActualSurvivalPoints

/-! Blocks carry their literal ordinal graphs and ranges in the given
universe. Passing to a tail changes only the lower bound used to obtain a
block. In particular the entire order type is retained in the extension. -/

noncomputable section
namespace IU.CardinalFoundation.Survival
open scoped Ordinal
universe u

variable {M N B : ZFSet.{u}} {θ a δ : Ordinal.{u}} {C : ZFSet.{u} → Prop}

def blockGraph (f : Set.Iio δ → Ordinal.{u}) : ZFSet.{u} :=
  Inside.ordGraph (fun i : δ.ToType => (f i.toOrd).toZFSet)

def blockImage (f : Set.Iio δ → Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.range (fun i : δ.ToType => (f i.toOrd).toZFSet)

theorem blockImage_iff (f : Set.Iio δ → Ordinal.{u}) (z : ZFSet.{u}) :
    z ∈ blockImage f ↔ ∃ i : Set.Iio δ, (f i).toZFSet = z := by
  rw [blockImage,ZFSet.mem_range]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i.toOrd,h⟩
  · rintro ⟨i,h⟩
    exact ⟨Ordinal.ToType.mk i,by rwa [Ordinal.ToType.toOrd,OrderIso.symm_apply_apply]⟩

theorem blockGraph_iff (f : Set.Iio δ → Ordinal.{u}) (x y : ZFSet.{u}) :
    ZFSet.pair x y ∈ blockGraph f ↔
      ∃ i : Set.Iio δ, i.val.toZFSet = x ∧ (f i).toZFSet = y := by
  rw [blockGraph,Inside.ordGraph,Inside.pair_mem_graph]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨i.toOrd,h⟩
  · rintro ⟨i,h⟩
    refine ⟨Ordinal.ToType.mk i,?_⟩
    simpa only [Ordinal.ToType.toOrd,OrderIso.symm_apply_apply] using h

theorem blockGraph_func (f : Set.Iio δ → Ordinal.{u}) :
    ZFSet.IsFunc δ.toZFSet (blockImage f) (blockGraph f) :=
  Inside.ordGraph_isFunc (fun i => ZFSet.mem_range_self i)

def Blocks (M : ZFSet.{u}) (θ : Ordinal.{u}) (C : ZFSet.{u} → Prop) : Prop :=
  ∀ a < θ, ∀ δ < θ, ∃ f : Set.Iio δ → Ordinal.{u},
    StrictMono f ∧ blockGraph f ∈ M ∧ blockImage f ∈ M ∧
      ∃ t < θ, ∀ i, a < f i ∧ f i < t ∧ C (f i).toZFSet

theorem Blocks.after (h : Blocks M θ C) (ha : a < θ) :
    Blocks M θ (Survival.after C a) := by
  intro b hb δ hδ
  obtain ⟨f,hf,hg,hr,t,ht,s⟩ := h _ (max_lt ha hb) δ hδ
  refine ⟨f,hf,hg,hr,t,ht,fun i => ?_⟩
  obtain ⟨lo,hi,c⟩ := s i
  obtain ⟨ia,ib⟩ := max_lt_iff.mp lo
  exact ⟨ib,hi,after_iff.mpr ⟨c,ia⟩⟩

theorem Blocks.mono (h : Blocks M θ C) (sub : M ⊆ N) : Blocks N θ C := by
  intro b hb δ hδ
  obtain ⟨f,hf,hg,hr,s⟩ := h b hb δ hδ
  exact ⟨f,hf,sub hg,sub hr,s⟩

/-- A single internally represented block of length omega provides the
representatives. The end cut is a further point above the whole block. -/
theorem Blocks.representatives (h : Blocks M θ C) (pts : Points θ B C)
    (infinite : ω < θ) (a : Ordinal.{u}) (ha : a < θ) :
    ∃ c b : Ordinal.{u}, ∃ R ∈ M, a < c ∧ Silver.Representatives C c b R := by
  obtain ⟨f,hf,_,hr,t,ht,s⟩ := h a ha ω infinite
  obtain ⟨b,_,tb,pb⟩ := pts.2.1 t ht
  let j : Set.Iio (ω : Ordinal.{u}) := ⟨0,Ordinal.omega0_pos⟩
  refine ⟨f j,b,_,hr,(s j).1,(s j).2.2,pb,(blockImage_iff _ _).mpr ⟨j,rfl⟩,?_⟩
  intro z hz
  obtain ⟨i,rfl⟩ := (blockImage_iff _ _).mp hz
  let k : Set.Iio (ω : Ordinal.{u}) :=
    ⟨Order.succ i.val,Ordinal.isSuccLimit_omega0.succ_lt i.prop⟩
  have ji : j ≤ i := show (0 : Ordinal.{u}) ≤ i.val from bot_le
  have ik : i < k := Order.lt_succ i.val
  exact ⟨(s i).2.2,fun l => (hf.monotone ji).not_gt (Ordinal.toZFSet_mem_toZFSet_iff.mp l),
    Ordinal.toZFSet_mem_toZFSet_iff.mpr ((s i).2.1.trans tb),
    _,(blockImage_iff _ _).mpr ⟨k,rfl⟩,Ordinal.toZFSet_mem_toZFSet_iff.mpr (hf ik)⟩

/-- Reindex a block by the small type of positions of the actual ordinal.
The graph already in M labels these very positions by their ordinal values.
Its induced membership order is the given strict well-order, including
when the requested order is empty. -/
theorem Blocks.ordered (h : Blocks M θ C) (ha : a < θ) (hδ : δ < θ) :
    ∃ g : δ.ToType ↪o Ordinal.{u}, ∃ Q ∈ M, ∃ R ∈ M,
      ZFSet.IsFunc δ.toZFSet R Q ∧
      (∀ i : δ.ToType, ∀ z, ZFSet.pair (i : Ordinal).toZFSet z ∈ Q ↔ (g i).toZFSet = z) ∧
      (∀ z, z ∈ R ↔ ∃ i : δ.ToType, (g i).toZFSet = z) ∧
      (∀ i j, (g i).toZFSet ∈ (g j).toZFSet ↔ i < j) ∧
      WellFounded (fun i j => (g i).toZFSet ∈ (g j).toZFSet) ∧
      WellFounded (fun x y : R => x.val ∈ y.val) ∧
      ∃ t < θ, ∀ i, a < g i ∧ g i < t ∧ C (g i).toZFSet := by
  obtain ⟨f,hf,hg,hr,t,ht,s⟩ := h a ha δ hδ
  have inc : StrictMono (fun i : δ.ToType => f i.toOrd) :=
    hf.comp (@Ordinal.ToType.mk δ).symm.strictMono
  let g : δ.ToType ↪o Ordinal.{u} := OrderEmbedding.ofStrictMono _ inc
  refine ⟨g,_,hg,_,hr,blockGraph_func _,?_,?_,?_,?_,?_,t,ht,fun i => s i.toOrd⟩
  · exact fun i z => Inside.pair_mem_ordGraph _ i z
  · exact fun _ => ZFSet.mem_range
  · exact fun _ _ => Ordinal.toZFSet_mem_toZFSet_iff.trans g.lt_iff_lt
  · exact InvImage.wf (fun i => (g i).toZFSet) ZFSet.mem_wf
  · exact InvImage.wf Subtype.val ZFSet.mem_wf

end IU.CardinalFoundation.Survival
