import IUActualSurvivalGround

/-!
# Obtaining arbitrary old blocks from the class, without a block hypothesis

Enumerate the given class above a fixed bound by the least possible
choices. The two applications of ordinary Replacement collect respectively
the values and their ordered pairs. The domain is an actual ordinal of
the ground, which need not be regular.
-/

noncomputable section
namespace IU.CardinalFoundation.Survival
namespace Ambient
open FirstOrder FirstOrder.Language Relative CutTemplate
universe u
attribute [local instance] structureOnX

namespace World
variable (W : World.{u})

def eligible (C : ZFSet.{u} → Prop) (a F i y : ZFSet.{u}) :=
  C y ∧ a ∈ y ∧ ∀ j z : W.X, j.val ∈ i → ZFSet.pair j.val z.val ∈ F → z.val ∈ y

def nextPoint (C : ZFSet.{u} → Prop) (a F i y : ZFSet.{u}) :=
  W.eligible C a F i y ∧ ∀ z : W.X, z.val ∈ y → ¬ W.eligible C a F i z.val

def partialList (C : ZFSet.{u} → Prop) (a F i : ZFSet.{u}) :=
  ∀ j : W.X, j.val ∈ i → (∃ z : W.X, ZFSet.pair j.val z.val ∈ F) ∧
    ∀ z : W.X, ZFSet.pair j.val z.val ∈ F → W.nextPoint C a F j.val z.val

def entry (C : ZFSet.{u} → Prop) (a i y : ZFSet.{u}) :=
  ∃ F : W.X, W.partialList C a F.val i ∧ W.nextPoint C a F.val i y

end World

namespace DP
variable {I : Type} {D K f t : I} {a F i y : Fn.{u} I}

theorem eligible (D K f t : I) (ha : DF a) (hF : DF F) (hi : DF i) (hy : DF y) :
    DP (I := I) (fun W v => W.eligible (ClassOf D K f t W v) (a W v)
      (F W v) (i W v) (y W v)) := by
  have j := (DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)).up
  have z := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have test : DP (I := I) (fun W v => ClassOf D K f t W v (y W v)) := by
    have p := point.{u} (I := I ⊕ Fin 1) (.inl D) (.inl K) (.inl f) (.inl t) (.inr 0)
    apply ((hy.2.and p).ex).congr
    intro W v
    change (∃ x : W.X, x.val = y W v ∧ ClassOf D K f t W v x.val) ↔ _
    exact ⟨fun ⟨x,h,r⟩ => h ▸ r,fun h => ⟨⟨_,hy.1 W v⟩,rfl,h⟩⟩
  exact test.and ((ha.mem hy).and (((j.mem hi.up.up).imp
    (((j.pair z).mem hF.up.up).imp (z.mem hy.up.up))).all.all))

theorem nextPoint (D K f t : I) (ha : DF a) (hF : DF F) (hi : DF i) (hy : DF y) :
    DP (I := I) (fun W v => W.nextPoint (ClassOf D K f t W v) (a W v)
      (F W v) (i W v) (y W v)) := by
  have z := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have p := eligible (.inl D) (.inl K) (.inl f) (.inl t) ha.up hF.up hi.up z
  exact (eligible D K f t ha hF hi hy).and ((z.mem hy.up).imp p.neg).all

theorem partialList (D K f t : I) (ha : DF a) (hF : DF F) (hi : DF i) :
    DP (I := I) (fun W v => W.partialList (ClassOf D K f t W v) (a W v)
      (F W v) (i W v)) := by
  have j := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have z := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  let q : I → (I ⊕ Fin 1) ⊕ Fin 1 := Sum.inl ∘ Sum.inl
  have cell := (j.up.pair z).mem hF.up.up
  have rule := nextPoint (q D) (q K) (q f) (q t) ha.up.up hF.up.up j.up z
  exact ((j.mem hi.up).imp (cell.ex.and (cell.imp rule).all)).all

theorem entry (D K f t : I) (ha : DF a) (hi : DF i) (hy : DF y) :
    DP (I := I) (fun W v => W.entry (ClassOf D K f t W v) (a W v)
      (i W v) (y W v)) := by
  have g := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have p := partialList (.inl D) (.inl K) (.inl f) (.inl t) ha.up g hi.up
  exact (p.and (nextPoint (.inl D) (.inl K) (.inl f) (.inl t) ha.up g hi.up hy.up)).ex

end DP

namespace World
variable (W : World.{u}) {C : ZFSet.{u} → Prop} {B a F G i y z : ZFSet.{u}}
  {α δ : Ordinal.{u}}

theorem past {j : ZFSet.{u}} (ho : i.IsOrdinal) (p : W.partialList C a F i) (hj : j ∈ i) :
    W.partialList C a F j := fun k hk => p k (ho.mem_trans hk hj)

theorem row_entry (ho : i.IsOrdinal) (p : W.partialList C a F i) (hf : F ∈ W.X)
    (j w : W.X) (hj : j.val ∈ i) (hw : ZFSet.pair j.val w.val ∈ F) :
    W.entry C a j.val w.val := ⟨⟨_,hf⟩,W.past ho p hj,(p j hj).2 w hw⟩

theorem entry_unique (pts : Points W.θ B C) (ho : i.IsOrdinal)
    (h : W.entry C a i y) (g : W.entry C a i z) : y = z := by
  induction i using ZFSet.inductionOn generalizing y z with
  | _ i ih =>
    obtain ⟨s,p,h⟩ := h
    obtain ⟨t,q,g⟩ := g
    have eq (j w : W.X) (hj : j.val ∈ i) :
        ZFSet.pair j.val w.val ∈ s.val ↔ ZFSet.pair j.val w.val ∈ t.val := by
      constructor
      · intro r
        obtain ⟨v,hv⟩ := (q j hj).1
        have e := ih _ hj (ho.mem hj) (W.row_entry ho p s.prop j w hj r)
          (W.row_entry ho q t.prop j v hj hv)
        rw [e]
        exact hv
      · intro r
        obtain ⟨v,hv⟩ := (p j hj).1
        have e := ih _ hj (ho.mem hj) (W.row_entry ho q t.prop j w hj r)
          (W.row_entry ho p s.prop j v hj hv)
        rw [e]
        exact hv
    obtain ⟨b,hb,rfl⟩ := pts.1 _ h.1.1
    obtain ⟨c,hc,rfl⟩ := pts.1 _ g.1.1
    rcases lt_trichotomy b c with l|rfl|l
    · exact (g.2 ⟨_,W.index_mem hb⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
        ⟨h.1.1,h.1.2.1,fun j w hj e => h.1.2.2 j w hj ((eq j w hj).mpr e)⟩).elim
    · rfl
    · exact (h.2 ⟨_,W.index_mem hc⟩ (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
        ⟨g.1.1,g.1.2.1,fun j w hj e => g.1.2.2 j w hj ((eq j w hj).mp e)⟩).elim

theorem entry_formulas (u : Uniform W.X W.θ C) (ha : a ∈ W.X) :
    ∃ (v : Fin 5 → ↥W.X) (φ ψ : language.Formula (Fin 7)), ∀ y i : W.X,
      (φ.Realize (Fin.cons y (Fin.cons i v)) ↔ W.entry C a i.val y.val) ∧
      (ψ.Realize (Fin.cons y (Fin.cons i v)) ↔
        ∃ z : W.X, W.entry C a i.val z.val ∧ y.val = ZFSet.pair i.val z.val) := by
  obtain ⟨D,hD,K,hK,f,hf,t,ht,rfl⟩ := u
  let v : Fin 5 → ↥W.X := ![⟨_,hD⟩,⟨_,hK⟩,⟨_,hf⟩,⟨_,W.index_mem ht⟩,⟨_,ha⟩]
  have q (i : Fin 7) := DF.var.{u} i
  have r := DF.var.{u} (I := Fin 7 ⊕ Fin 1) (.inr 0)
  have d := DP.entry 2 3 4 5 (q 6) (q 1) (q 0)
  have e := DP.entry (.inl 2) (.inl 3) (.inl 4) (.inl 5) (q 6).up (q 1).up r
  have p := (e.and ((q 0).up.eq ((q 1).up.pair r))).ex
  exact ⟨v,d.choose,p.choose,fun y i =>
    ⟨d.choose_spec W (Fin.cons y (Fin.cons i v)),p.choose_spec W (Fin.cons y (Fin.cons i v))⟩⟩

theorem entry_sets (normal : Normal W.X W.tr) (pts : Points W.θ B C)
    (u : Uniform W.X W.θ C) (ha : a ∈ W.X) (hd : δ < W.θ)
    (prev : ∀ i < δ, ∃ y : W.X, W.entry C a i.toZFSet y.val) :
    ∃ F ∈ W.X, ∃ U ∈ W.X,
      (∀ z, z ∈ F ↔ ∃ i < δ, ∃ y : W.X, W.entry C a i.toZFSet y.val ∧
        z = ZFSet.pair i.toZFSet y.val) ∧
      (∀ z, z ∈ U ↔ ∃ i < δ, W.entry C a i.toZFSet z) := by
  obtain ⟨v,φ,ψ,r⟩ := W.entry_formulas u ha
  let d : W.X := ⟨_,W.index_mem hd⟩
  have total (i : W.X) (hi : i.val ∈ d.val) : ∃! y : W.X, W.entry C a i.val y.val := by
    obtain ⟨b,hb,eq⟩ := Ordinal.mem_toZFSet_iff.mp hi
    rw [←eq]
    obtain ⟨y,hy⟩ := prev b hb
    exact ⟨y,hy,fun z hz => Subtype.ext (W.entry_unique pts (ZFSet.isOrdinal_toZFSet _) hz hy)⟩
  obtain ⟨F,hF⟩ := W.functional_replacement normal d v ψ (by
    intro i hi
    obtain ⟨y,h,g⟩ := total i hi
    refine ⟨⟨_,W.pair i.prop y.prop⟩,(r _ _).2.mpr ⟨y,h,rfl⟩,?_⟩
    intro z hz
    obtain ⟨w,t,e⟩ := (r _ _).2.mp hz
    exact Subtype.ext (by rw [e,g w t]))
  obtain ⟨U,hU⟩ := W.functional_replacement normal d v φ (by
    intro i hi
    exact (existsUnique_congr fun y => (r y i).1).mpr (total i hi))
  refine ⟨_,F.prop,_,U.prop,fun z => ?_,fun z => ?_⟩
  · constructor
    · intro h
      obtain ⟨i,hi,t⟩ := (hF ⟨_,W.tr.mem_trans h F.prop⟩).mp h
      obtain ⟨y,q,e⟩ := (r _ _).2.mp t
      obtain ⟨b,hb,eq⟩ := Ordinal.mem_toZFSet_iff.mp hi
      exact ⟨b,hb,y,by rw [eq]; exact q,by rw [eq]; exact e⟩
    · rintro ⟨i,hi,y,h,rfl⟩
      have h' := W.index_mem (hi.trans hd)
      exact (hF ⟨_,W.pair h' y.prop⟩).mpr
        ⟨⟨_,h'⟩,Ordinal.toZFSet_mem_toZFSet_iff.mpr hi,(r _ _).2.mpr ⟨y,h,rfl⟩⟩
  · constructor
    · intro h
      obtain ⟨i,hi,t⟩ := (hU ⟨_,W.tr.mem_trans h U.prop⟩).mp h
      obtain ⟨b,hb,eq⟩ := Ordinal.mem_toZFSet_iff.mp hi
      exact ⟨b,hb,by rw [eq]; exact (r _ _).1.mp t⟩
    · rintro ⟨i,hi,h⟩
      obtain ⟨y,hy⟩ := prev _ hi
      obtain rfl := W.entry_unique pts (ZFSet.isOrdinal_toZFSet _) h hy
      exact (hU y).mpr ⟨⟨_,W.index_mem (hi.trans hd)⟩,
        Ordinal.toZFSet_mem_toZFSet_iff.mpr hi,(r _ _).1.mpr hy⟩

theorem entry_less (pts : Points W.θ B C) {i j : Ordinal.{u}} (l : i < j) (hj : j < W.θ)
    (r : W.entry C a i.toZFSet y) (q : W.entry C a j.toZFSet z) : y ∈ z := by
  obtain ⟨F,p,h⟩ := q
  let u : W.X := ⟨_,W.index_mem (l.trans hj)⟩
  have e : u.val ∈ j.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr l
  obtain ⟨w,t⟩ := (p u e).1
  have g := W.row_entry (ZFSet.isOrdinal_toZFSet _) p F.prop u w e t
  exact W.entry_unique pts (ZFSet.isOrdinal_toZFSet _) g r ▸ h.1.2.2 u w e t

theorem entry_exists (normal : Normal W.X W.tr) (pts : Points W.θ B C)
    (u : Uniform W.X W.θ C) (ha : α < W.θ) (hd : δ < W.θ) :
    ∃ y : W.X, W.entry C α.toZFSet δ.toZFSet y.val := by
  induction δ using WellFoundedLT.induction with
  | ind δ ih =>
    have prev (i) (hi : i < δ) := ih i hi (hi.trans hd)
    obtain ⟨F,hF,U,hU,p,q⟩ := W.entry_sets normal pts u (W.index_mem ha) hd prev
    have row (i : Ordinal.{u}) (y) :
        ZFSet.pair i.toZFSet y ∈ F ↔ i < δ ∧ W.entry C α.toZFSet i.toZFSet y := by
      rw [p]
      constructor
      · rintro ⟨j,hj,w,t,e⟩
        obtain ⟨l,r⟩ := ZFSet.pair_inj.mp e
        rw [Ordinal.toZFSet_injective l,r]
        exact ⟨hj,t⟩
      · rintro ⟨hi,t⟩
        obtain ⟨w,r⟩ := prev _ hi
        exact ⟨i,hi,w,r,by rw [W.entry_unique pts (ZFSet.isOrdinal_toZFSet _) t r]⟩
    have past : W.partialList C α.toZFSet F δ.toZFSet := by
      intro j hj
      obtain ⟨i,hi,e⟩ := Ordinal.mem_toZFSet_iff.mp hj
      rw [←e]
      obtain ⟨w,r⟩ := prev _ hi
      refine ⟨⟨w,(row _ _).mpr ⟨hi,r⟩⟩,?_⟩
      intro z hz
      obtain ⟨T,t,h⟩ := ((row _ _).mp hz).2
      have eq (k v : W.X) (le : k.val ∈ i.toZFSet) :
          ZFSet.pair k.val v.val ∈ F ↔ ZFSet.pair k.val v.val ∈ T.val := by
        obtain ⟨b,hb,l⟩ := Ordinal.mem_toZFSet_iff.mp le
        have r' (y : W.X) (s : ZFSet.pair k.val y.val ∈ T.val) :=
          W.row_entry (ZFSet.isOrdinal_toZFSet _) t T.prop k y le s
        constructor
        · intro g
          obtain ⟨v',hv⟩ := (t k le).1
          have f : W.entry C α.toZFSet k.val v.val := by
            rw [←l] at g ⊢
            exact ((row _ _).mp g).2
          rw [W.entry_unique pts ((ZFSet.isOrdinal_toZFSet _).mem le) f (r' v' hv)]
          exact hv
        · intro g
          have f := r' _ g
          rw [←l] at f ⊢
          exact (row _ _).mpr ⟨hb.trans hi,f⟩
      have spec (y : ZFSet.{u}) :
          W.eligible C α.toZFSet F i.toZFSet y ↔ W.eligible C α.toZFSet T.val i.toZFSet y :=
        ⟨fun l => ⟨l.1,l.2.1,fun k v m s => l.2.2 k v m ((eq k v m).mpr s)⟩,
         fun l => ⟨l.1,l.2.1,fun k v m s => l.2.2 k v m ((eq k v m).mp s)⟩⟩
      exact ⟨(spec _).mpr h.1,fun y hy l => h.2 y hy ((spec _).mp l)⟩
    have ord (y) (hy : y ∈ U) : y.IsOrdinal := by
      obtain ⟨_,_,_,_,t⟩ := (q _).mp hy
      obtain ⟨_,_,rfl⟩ := pts.1 _ t.1.1
      exact ZFSet.isOrdinal_toZFSet _
    have ho : (ZFSet.sUnion U).IsOrdinal := by
      refine ZFSet.isOrdinal_iff_forall_mem_isOrdinal.mpr
        ⟨ZFSet.IsTransitive.sUnion' (fun y hy => (ord y hy).isTransitive),?_⟩
      intro z hz
      obtain ⟨w,hw,h⟩ := ZFSet.mem_sUnion.mp hz
      exact (ord w hw).mem h
    obtain ⟨l,hl,un⟩ := (W.ordinal_iff ⟨_,W.big hU⟩).mp ho
    change ZFSet.sUnion U = l.toZFSet at un
    obtain ⟨b,hb,lt,m⟩ := pts.2.1 _ (max_lt ha hl)
    have start : W.eligible C α.toZFSet F δ.toZFSet b.toZFSet := by
      obtain ⟨ab,lb⟩ := max_lt_iff.mp lt
      refine ⟨m,Ordinal.toZFSet_mem_toZFSet_iff.mpr ab,?_⟩
      intro j w hj hw
      obtain ⟨i,hi,e⟩ := Ordinal.mem_toZFSet_iff.mp hj
      rw [←e] at hw
      have h : w.val ∈ U := (q _).mpr ⟨i,hi,((row _ _).mp hw).2⟩
      have sub : w.val ⊆ ZFSet.sUnion U := fun _ k => ZFSet.mem_sUnion_of_mem k h
      rcases (ord _ h).eq_or_mem_of_subset ho sub with eq|le
      · exact eq.symm ▸ (show ZFSet.sUnion U ∈ b.toZFSet from
          un.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr lb)
      · exact (ZFSet.isOrdinal_toZFSet b).mem_trans le
          (show ZFSet.sUnion U ∈ b.toZFSet from un.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr lb)
    let S := {z : ZFSet.{u} | W.eligible C α.toZFSet F δ.toZFSet z}
    obtain ⟨y,h,min⟩ := ZFSet.mem_wf.has_min S ⟨_,start⟩
    obtain ⟨n,hn,rfl⟩ := pts.1 _ h.1
    exact ⟨⟨_,W.index_mem hn⟩,⟨_,hF⟩,past,h,fun z hz t => min _ t hz⟩

theorem blocks_of_points (normal : Normal W.X W.tr) (pts : Points W.θ B C)
    (u : Uniform W.X W.θ C) : Blocks W.X W.θ C := by
  intro a ha δ hd
  have prev (i) (hi : i < δ) := W.entry_exists normal pts u ha (hi.trans hd)
  have make (i : Set.Iio δ) : ∃ b < W.θ,
      W.entry C a.toZFSet i.val.toZFSet b.toZFSet := by
    obtain ⟨y,h⟩ := prev _ i.prop
    obtain ⟨b,hb,eq⟩ := pts.1 _ h.choose_spec.2.1.1
    exact ⟨b,hb,eq ▸ h⟩
  choose f hf r using make
  have inc : StrictMono f := fun i j h => Ordinal.toZFSet_mem_toZFSet_iff.mp
    (W.entry_less pts h (j.prop.trans hd) (r i) (r j))
  obtain ⟨F,hF,U,hU,p,q⟩ := W.entry_sets normal pts u (W.index_mem ha) hd prev
  have graph : F = blockGraph f := by
    apply ZFSet.ext
    intro z
    rw [p]
    constructor
    · rintro ⟨i,hi,y,h,rfl⟩
      rw [W.entry_unique pts (ZFSet.isOrdinal_toZFSet _) h (r ⟨i,hi⟩)]
      exact (blockGraph_iff f _ _).mpr ⟨⟨i,hi⟩,rfl,rfl⟩
    · intro h
      obtain ⟨i,_,y,_,rfl⟩ := ZFSet.mem_prod.mp ((blockGraph_func f).1 h)
      obtain ⟨i,rfl,rfl⟩ := (blockGraph_iff _ _ _).mp h
      exact ⟨i.val,i.prop,⟨_,W.index_mem (hf i)⟩,r i,rfl⟩
  have ran : U = blockImage f := by
    apply ZFSet.ext
    intro z
    rw [q,blockImage_iff]
    exact ⟨fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,W.entry_unique pts (ZFSet.isOrdinal_toZFSet _)
      (r ⟨i,hi⟩) h⟩, fun ⟨i,e⟩ => ⟨i.val,i.prop,e ▸ r i⟩⟩
  obtain ⟨v,hv⟩ := W.entry_exists normal pts u ha hd
  obtain ⟨t,ht,eq⟩ := pts.1 _ hv.choose_spec.2.1.1
  refine ⟨f,inc,graph ▸ hF,ran ▸ hU,t,ht,fun i => ?_⟩
  have z := (r i).choose_spec.2.1
  exact ⟨Ordinal.toZFSet_mem_toZFSet_iff.mp z.2.1,
    Ordinal.toZFSet_mem_toZFSet_iff.mp (eq ▸ W.entry_less pts i.prop hd (r i) hv),z.1⟩

end World
end Ambient

end IU.CardinalFoundation.Survival
