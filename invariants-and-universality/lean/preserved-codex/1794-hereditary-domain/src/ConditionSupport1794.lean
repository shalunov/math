import BoundedEquality1794

/-! The dense back-and-forth equation in the ground computes the
actual Boolean beq on the original name trees. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}
variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}
variable {T S : Obj.{u}} {m n : Name B} {p : P}

theorem pick_sup {I : Type (u+1)} (f : I → B) (hp : e.image p ≤ ⨆ i, f i) :
    ∃ i, ∃ q ≤ p, e.image q ≤ f i := by
  have h : ∃ i, ⊥ < e.image p ⊓ f i := by
    by_contra! h
    have hd : Disjoint (e.image p) (⨆ i, f i) :=
      disjoint_iSup_iff.mpr fun i => disjoint_iff_inf_le.mpr (by by_contra he; exact h i (lt_of_le_not_ge bot_le he))
    exact (e.pos p).not_ge (hd le_rfl hp)
  obtain ⟨i,hi⟩ := h
  exact ⟨i,e.refine _ _ hi⟩

theorem refine_iff {u v : B} :
    e.image p ⊓ u ≤ v ↔ ∀ q ≤ p, e.image q ≤ u → ∃ s ≤ q, e.image s ≤ v := by
  constructor
  · exact fun h q hq hu => ⟨q,le_rfl,(le_inf (e.mono hq) hu).trans h⟩
  intro h
  by_contra hn
  have h₀ : ⊥ < e.image p ⊓ (u ⊓ vᶜ) := by
    rw [← inf_assoc]
    exact lt_of_le_not_ge bot_le fun he =>
      hn (by simpa only [compl_compl] using
        le_compl_iff_disjoint_right.mpr (disjoint_iff_inf_le.mpr he))
  obtain ⟨q,hq,hq'⟩ := e.refine _ _ h₀
  obtain ⟨s,hs,hs'⟩ := h q hq (hq'.trans inf_le_left)
  have he := le_inf hs' ((e.mono hs).trans (hq'.trans inf_le_right))
  rw [inf_compl_eq_bot] at he
  exact (e.pos s).not_ge he

theorem below_iff {v : B} : e.image p ≤ v ↔ ∀ q ≤ p, ∃ s ≤ q, e.image s ≤ v := by
  simpa only [inf_top_eq,le_top,forall_true_left] using
    (refine_iff (e := e) (p := p) (u := ⊤) (v := v))

theorem child_mem (ht : Trans T) (ha : pack e k m ∈ T) (hm : Principal e m) (i : m.idx) :
    pack e k (m.item i) ∈ T := by
  cases m with
  | sup I f w =>
    rw [Principal] at hm
    obtain ⟨p,hp⟩ := (hm i).1
    exact pair_down ht ha ((pack_mem _ _ _ _).mpr ⟨i,p,hp,.refl _⟩)

theorem principal_at (hm : Principal e m) (i : m.idx) :
    (∃ p, e.image p = m.weight i) ∧ Principal e (m.item i) := by
  cases m with
  | sup I f w =>
    rw [Principal] at hm
    exact hm i

theorem match_iff (o : OrderCode C R k) (r : Reflects e) (ht : Trans T)
    (hm : Principal e m) (hn : Principal e n) (ha : pack e k m ∈ T) (hb : pack e k n ∈ T)
    (ih : ∀ i : m.idx, ∀ j : n.idx, ∀ s : P, Rel S (pack e k (m.item i))
      (pack e k (n.item j)) (k s) ↔ e.image s ≤ beq (m.item i) (n.item j)) :
    Match T C R S (pack e k m) (pack e k n) (k p) ↔ e.image p ≤ sub m n := by
  unfold sub
  rw [le_iInf_iff]
  constructor
  · intro h i
    apply le_himp_iff.mpr
    apply refine_iff.mpr
    intro q hq hu
    obtain ⟨v,hv⟩ := (principal_at hm i).1
    obtain ⟨y,_,w,_,he,s,hs,hsq,hsw,hrel⟩ := h _ (child_mem ht ha hm i) _ (o.inside v)
      ((pack_mem _ _ _ _).mpr ⟨i,v,hv,.refl _⟩) _ (o.inside q) ((o.order q p).mpr hq)
      ((o.order q v).mpr (r _ _ (hu.trans_eq hv.symm)))
    obtain ⟨j,t,ht',et⟩ := (pack_mem _ _ _ _).mp he
    obtain ⟨ey,ew⟩ := groundPair_inj et
    obtain ⟨s',es⟩ := (o.carrier _).mp hs
    have h₁ := (o.order s' q).mp ((PSet.Mem.congr_left (pairSet_congr es (.refl _))).mp hsq)
    have h₂ := (o.order s' t).mp ((PSet.Mem.congr_left (pairSet_congr es ew)).mp hsw)
    exact ⟨_,h₁,le_iSup_of_le j (le_inf ((e.mono h₂).trans_eq ht')
      ((ih i j s').mp (hrel.move (.refl _) ey es)))⟩
  · intro h x _ v _ he q hq hl hu
    obtain ⟨i,t,ht',et⟩ := (pack_mem _ _ _ _).mp he
    obtain ⟨ex,ev⟩ := groundPair_inj et
    obtain ⟨q',eq⟩ := (o.carrier _).mp hq
    have h₁ := (o.order q' p).mp ((PSet.Mem.congr_left (pairSet_congr eq (.refl _))).mp hl)
    have h₂ := (o.order q' t).mp ((PSet.Mem.congr_left (pairSet_congr eq ev)).mp hu)
    have hh := (le_inf (e.mono h₁) ((e.mono h₂).trans_eq ht')).trans (le_himp_iff.mp (h i))
    obtain ⟨j,s,hs,hs'⟩ := pick_sup (fun j => n.weight j ⊓ beq (m.item i) (n.item j)) hh
    obtain ⟨w,hw⟩ := (principal_at hn j).1
    exact ⟨_,child_mem ht hb hn j,_,o.inside w,(pack_mem _ _ _ _).mpr ⟨j,w,hw,.refl _⟩,
      _,o.inside s,(PSet.Mem.congr_left (pairSet_congr (.refl _) eq)).mpr ((o.order _ _).mpr hs),
      (o.order _ _).mpr (r _ _ ((hs'.trans inf_le_left).trans_eq hw.symm)),
      ((ih i j s).mpr (hs'.trans inf_le_right)).move ex.symm (.refl _) (.refl _)⟩

theorem fixed_beq (o : OrderCode C R k) (r : Reflects e) (ht : Trans T) (f : Fixed T C R S)
    (hm : Principal e m) (hn : Principal e n) (ha : pack e k m ∈ T) (hb : pack e k n ∈ T)
    (p : P) : Rel S (pack e k m) (pack e k n) (k p) ↔ e.image p ≤ beq m n := by
  induction m generalizing n p with
  | sup I x w ih =>
    let m := Name.sup I x w
    have step (i : m.idx) (j : n.idx) (s : P) :=
      ih i (principal_at hm i).2 (principal_at hn j).2
        (child_mem ht ha hm i) (child_mem ht hb hn j) s
    have rev (j : n.idx) (i : m.idx) (s : P) : Rel S (pack e k (n.item j))
        (pack e k (m.item i)) (k s) ↔ e.image s ≤ beq (n.item j) (m.item i) := by
      rw [beq_symm]
      exact (show Rel _ _ _ _ ↔ Rel _ _ _ _ from ⟨Rel.flip,Rel.flip⟩).trans (step i j s)
    have l := match_iff (p := p) o r ht hm hn ha hb step
    have j := match_iff (p := p) o r ht hn hm hb ha rev
    rw [beq_iff,le_inf_iff,← l,← j]
    exact ⟨fun h => ⟨f.good _ ha _ hb _ (o.inside _) h,f.good _ hb _ ha _ (o.inside _) h.flip⟩,
      fun h => f.close _ ha _ hb _ (o.inside _) h.1 h.2⟩
end IU1794.Extension.Internal.Ordinary.Total
end
