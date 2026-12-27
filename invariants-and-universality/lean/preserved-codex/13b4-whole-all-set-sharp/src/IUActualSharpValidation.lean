import IUActualSharpCriterion

/-! First-order recognition of the indiscernible class, through set-sized cuts. -/

noncomputable section
namespace IU.CardinalFoundation.Silver

open FirstOrder FirstOrder.Language Relative IndiscernibleTerms Mark Presentation Inside CutTemplate
open scoped Ordinal Cardinal
universe u
variable {κ : Cardinal.{u}} {I : Type} {m n : ℕ}

def Paired (hk : κ.IsInaccessible) (v : Data κ) (D g h : ZFSet.{u}) : Prop :=
  (∀ t : Values κ (Fin 3), ZFSet.pair (t 0).val (t 1).val ∈ g →
    ZFSet.pair (t 0).val (t 2).val ∈ h →
    ((t 1).val ∈ D ∧ (t 2).val = (t 1).val) ∨
    ((t 1).val ∉ D ∧ (t 2).val ∉ D ∧ Point hk v (t 1).val ∧ Point hk v (t 2).val)) ∧
  ∀ t : Values κ (Fin 6), ZFSet.pair (t 0).val (t 1).val ∈ g →
    ZFSet.pair (t 0).val (t 2).val ∈ h → ZFSet.pair (t 3).val (t 4).val ∈ g →
    ZFSet.pair (t 3).val (t 5).val ∈ h → (t 1).val ∉ D → (t 4).val ∉ D →
    ((t 1).val ∈ (t 4).val ↔ (t 2).val ∈ (t 5).val)

theorem paired_def (hk : κ.IsInaccessible) (ρ : Fixed → I) (D g h : I) :
    DefP (fun v : Values κ I => Paired hk (v ∘ ρ) (v D).val (v g).val (v h).val) := by
  have t (i : Fin 3) := DefF.var (κ := κ) (I := I ⊕ Fin 3) (.inr i)
  have s (i : Fin 6) := DefF.var (κ := κ) (I := I ⊕ Fin 6) (.inr i)
  have fix := ((t 1).mem (DefF.var (.inl D))).and ((t 2).eq (t 1))
  have move := ((t 1).mem (DefF.var (.inl D))).not.and
    (((t 2).mem (DefF.var (.inl D))).not.and ((point_def hk (Sum.inl ∘ ρ) (.inr 1)).and
      (point_def hk (Sum.inl ∘ ρ) (.inr 2))))
  have one := (((t 0).pair (t 1) hk).mem (DefF.var (.inl g))).imp
    ((((t 0).pair (t 2) hk).mem (DefF.var (.inl h))).imp (fix.or move))
  have two := ((s 1).mem (DefF.var (.inl D))).not.imp
    (((s 4).mem (DefF.var (.inl D))).not.imp (((s 1).mem (s 4)).iff ((s 2).mem (s 5))))
  have at' (i j : Fin 6) (k : I) := ((s i).pair (s j) hk).mem (DefF.var (.inl k))
  exact one.alls.and ((at' 0 1 g).imp ((at' 0 2 h).imp
    ((at' 3 4 g).imp ((at' 3 5 h).imp two)))).alls

theorem paired_iff (hk : κ.IsInaccessible) (p : Data κ) (D E : Cell κ)
    (v w : Fin n → ↥E.val) :
    Paired hk p D.val (tuple v) (tuple w) ↔
      Align (Points hk p) D.val (Subtype.val ∘ v) (Subtype.val ∘ w) := by
  let x (j : Fin n) : Cell κ := ⟨_,(ZFSet.isTransitive_vonNeumann _).mem_trans (v j).prop E.prop⟩
  let y (j : Fin n) : Cell κ := ⟨_,(ZFSet.isTransitive_vonNeumann _).mem_trans (w j).prop E.prop⟩
  let k (j : Fin n) : Cell κ := ⟨_,nat_mem hk j.val⟩
  have g (j) : ZFSet.pair (k j).val (x j).val ∈ tuple v := (mem_argumentGraph j _).mpr rfl
  have h (j) : ZFSet.pair (k j).val (y j).val ∈ tuple w := (mem_argumentGraph j _).mpr rfl
  have read {i a b} (ha : ZFSet.pair i a ∈ tuple v) (hb : ZFSet.pair i b ∈ tuple w) :
      ∃ j, a = (v j).val ∧ b = (w j).val := by
    obtain ⟨j,rfl,rfl⟩ := pair_mem_graph.mp ha
    exact ⟨j.down,rfl,(mem_argumentGraph j.down _).mp hb⟩
  constructor
  · rintro ⟨one,two⟩
    constructor
    · intro j
      rcases one ![k j,x j,y j] (g j) (h j) with fixed|⟨l,r,u,z⟩
      · exact .inl fixed
      exact .inr ⟨l,r,⟨(x j).prop,u⟩,⟨(y j).prop,z⟩⟩
    · intro i j
      exact two ![k i,x i,y i,k j,x j,y j] (g i) (h i) (g j) (h j)
  · rintro ⟨one,two⟩
    constructor
    · intro t hu hv
      obtain ⟨i,hi,hj⟩ := read hu hv
      rw [hi,hj]
      rcases one i with fixed|⟨l,r,u,z⟩
      · exact .inl fixed
      exact .inr ⟨l,r,u.2,z.2⟩
    · intro t hu hv hr hs
      obtain ⟨i,hi,hj⟩ := read hu hv
      obtain ⟨j,hk',hl⟩ := read hr hs
      rw [hi,hj,hk',hl]
      exact two i j

def Compare (hk : κ.IsInaccessible) (p : Data κ) (P D E : Cell κ) : Prop :=
  ∀ t : Values κ (Fin 4), (t 0).val ∈ om → Tree (V κ) (t 0).val (t 1).val →
    ((VectorOf (V κ) (t 0).val D.val (t 2).val →
      (Truth (V κ) E.val P.val (t 0).val (t 1).val (t 2).val ↔
       Truth (V κ) D.val P.val (t 0).val (t 1).val (t 2).val)) ∧
     (VectorOf (V κ) (t 0).val E.val (t 2).val → VectorOf (V κ) (t 0).val E.val (t 3).val →
      Paired hk p D.val (t 2).val (t 3).val →
      (Truth (V κ) E.val P.val (t 0).val (t 1).val (t 2).val ↔
       Truth (V κ) E.val P.val (t 0).val (t 1).val (t 3).val)))

theorem compare_def (hk : κ.IsInaccessible) (ρ : Fixed → I) (P D E : I) :
    DefP (fun v : Values κ I => Compare hk (v ∘ ρ) (v P) (v D) (v E)) := by
  have t (i : Fin 4) := DefF.var (κ := κ) (I := I ⊕ Fin 4) (.inr i)
  have u (i : I) := DefF.var (κ := κ) (I := I ⊕ Fin 4) (.inl i)
  have r (i : I) (j : Fin 4) := truth_def hk (u i) (u P) (t 0) (t 1) (t j)
  have s (i : I) (j : Fin 4) := vector_def hk (t 0) (u i) (t j)
  have fixed := (s D 2).imp ((r E 2).iff (r D 2))
  have rel := paired_def hk ((Sum.inl : I → I ⊕ Fin 4) ∘ ρ) (.inl D) (.inr 2) (.inr 3)
  have tail := (s E 2).imp ((s E 3).imp (rel.imp ((r E 2).iff (r E 3))))
  exact (((t 0).mem (omega_def hk)).imp ((tree_def hk (t 0) (t 1)).imp (fixed.and tail))).alls

theorem compare_iff (hk : κ.IsInaccessible) (p : Data κ) (P D E : Cell κ) (s : D.val ⊆ E.val) :
    Compare hk p P D E ↔
      Elementary P.val D.val P.val E.val ∧
      ∀ ⦃n : ℕ⦄ (φ : language.Formula (Fin n)) (v w : Fin n → ↥E.val),
        Align (Points hk p) D.val (Subtype.val ∘ v) (Subtype.val ∘ w) →
        (@Formula.Realize language _ (structureOn P.val E.val) _ φ v ↔
         @Formula.Realize language _ (structureOn P.val E.val) _ φ w) := by
  constructor
  · intro r
    have read {l : ℕ} (φ : language.Formula (Fin l)) (v w : Cell κ) :=
      r ![⟨_,nat_mem hk l⟩,⟨_,syntax_in_V hk φ⟩,v,w] (numeral_mem_omega _)
        ((tree_iff hk _).mpr ⟨φ,rfl⟩)
    refine ⟨⟨s,?_⟩,?_⟩
    · intro l φ v
      rw [← truth_iff hk E P,← truth_iff hk D P]
      exact (read φ ⟨_,tuple_mem hk D v⟩ D).1 ((tuple_iff hk D _).mpr ⟨v,rfl⟩)
    · intro l φ v w h
      rw [← truth_iff hk E P,← truth_iff hk E P]
      exact (read φ ⟨_,tuple_mem hk E v⟩ ⟨_,tuple_mem hk E w⟩).2
        ((tuple_iff hk E _).mpr ⟨v,rfl⟩) ((tuple_iff hk E _).mpr ⟨w,rfl⟩)
        ((paired_iff hk p D E v w).mpr h)
  · rintro ⟨el,tail⟩ t h0 ht
    obtain ⟨l,e⟩ := Internal.mem_ω.mp h0
    rw [e] at ht ⊢
    obtain ⟨φ,hφ⟩ := (tree_iff hk (t 1)).mp ht
    rw [← hφ]
    constructor
    · intro h
      obtain ⟨v,hv⟩ := (tuple_iff hk D (t 2)).mp h
      rw [hv]
      exact (truth_iff hk E P φ (inclusion s ∘ v)).trans ((el.choose_spec φ v).trans
        (truth_iff hk D P φ v).symm)
    · intro h k pat
      obtain ⟨v,hv⟩ := (tuple_iff hk E (t 2)).mp h
      obtain ⟨w,hw⟩ := (tuple_iff hk E (t 3)).mp k
      rw [hv,hw] at pat ⊢
      rw [truth_iff hk E P,truth_iff hk E P]
      exact tail φ v w ((paired_iff hk p D E v w).mp pat)

def Cof (hk : κ.IsInaccessible) (p : Data κ) : Prop :=
  ∀ i : Cell κ, i.val.IsOrdinal → ∃ j : Cell κ, i.val ∈ j.val ∧ Point hk p j.val

def Valid (hk : κ.IsInaccessible) (p : Data κ) (P : Cell κ) : Prop :=
  Cof hk p ∧ ∀ t : Values κ (Fin 4), Point hk p (t 0).val → Point hk p (t 1).val →
    ((t 0).val = (t 1).val ∨ (t 0).val ∈ (t 1).val) →
    Level (V κ) om P.val (t 0).val (t 2).val → Level (V κ) om P.val (t 1).val (t 3).val →
    Compare hk p P (t 2) (t 3)

theorem valid_def (hk : κ.IsInaccessible) (ρ : Fixed → I) (P : I) :
    DefP (fun v : Values κ I => Valid hk (v ∘ ρ) (v P)) := by
  let i : I ⊕ Fin 1 := .inr 0
  let j : (I ⊕ Fin 1) ⊕ Fin 1 := .inr 0
  have hit := ((DefF.var (.inl i)).mem (DefF.var j)).and
    (point_def hk (Sum.inl ∘ Sum.inl ∘ ρ) j)
  have cof := ((DefP.ordinalVar i).imp hit.ex).all
  let r : Fixed → I ⊕ Fin 4 := Sum.inl ∘ ρ
  have t (k : Fin 4) := DefF.var (κ := κ) (I := I ⊕ Fin 4) (.inr k)
  have cut (k l) := level_def hk (omega_def hk) (DefF.var (.inl P)) (t k) (t l)
  have cmp := compare_def hk r (.inl P) (.inr 2) (.inr 3)
  have le := ((t 0).eq (t 1)).or ((t 0).mem (t 1))
  exact cof.and ((point_def hk r (.inr 0)).imp ((point_def hk r (.inr 1)).imp
    (le.imp ((cut 0 2).imp ((cut 1 3).imp cmp))))).alls

theorem valid_iff (hk : κ.IsInaccessible) (p : Data κ) (P : Cell κ) :
    Valid hk p P ↔ GoodClass κ (Points hk p) P.val := by
  have sup (x) (h : Points hk p x) : x ∈ V κ ∧ x.IsOrdinal := ⟨h.1,h.2.1⟩
  rw [← local_iff hk]
  constructor
  · rintro ⟨cof,h⟩
    refine ⟨sup,?_,?_⟩
    · intro i hi
      obtain ⟨j,hj,r⟩ := cof ⟨_,ord_mem hi⟩ (ZFSet.isOrdinal_toZFSet _)
      refine ⟨_,ZFSet.mem_vonNeumann.mp j.prop,?_,?_⟩
      · rw [← Ordinal.toZFSet_mem_toZFSet_iff,r.1.toZFSet_rank_eq]
        exact hj
      rw [r.1.toZFSet_rank_eq]
      exact ⟨j.prop,r⟩
    · intro a b ha hb le
      have x := class_lt sup ha
      have y := class_lt sup hb
      let D : Cell κ := ⟨_,small hk P.val x⟩
      let E : Cell κ := ⟨_,small hk P.val y⟩
      have l : a.toZFSet = b.toZFSet ∨ a.toZFSet ∈ b.toZFSet :=
        le.eq_or_lt.imp (congrArg Ordinal.toZFSet) Ordinal.toZFSet_mem_toZFSet_iff.mpr
      exact (compare_iff hk p P D E (observed.monotone P.val le)).mp
        (h ![⟨_,ha.1⟩,⟨_,hb.1⟩,D,E] ha.2 hb.2 l ((level_iff hk P D x).mpr rfl)
          ((level_iff hk P E y).mpr rfl))
  · rintro ⟨_,cof,h⟩
    constructor
    · intro i hi
      obtain ⟨j,_,lt,q⟩ := cof _ (ZFSet.mem_vonNeumann.mp i.prop)
      exact ⟨⟨_,q.1⟩,show i.val ∈ j.toZFSet by
        simpa only [hi.toZFSet_rank_eq] using Ordinal.toZFSet_mem_toZFSet_iff.mpr lt,q.2⟩
    · intro t hc hd le r s
      have a := hc.1.toZFSet_rank_eq
      have b := hd.1.toZFSet_rank_eq
      have he : (t 0).val.rank ≤ (t 1).val.rank :=
        le.elim (fun e => (congrArg ZFSet.rank e).le) (fun l => (ZFSet.rank_lt_of_mem l).le)
      have de := (level_iff hk P (t 2) (ZFSet.mem_vonNeumann.mp (t 0).prop)).mp (by rwa [a])
      have ee := (level_iff hk P (t 3) (ZFSet.mem_vonNeumann.mp (t 1).prop)).mp (by rwa [b])
      have sub : (t 2).val ⊆ (t 3).val := by rw [de,ee]; exact observed.monotone _ he
      apply (compare_iff hk p P (t 2) (t 3) sub).mpr
      rw [de,ee]
      exact h _ _ (show Points hk p (t 0).val.rank.toZFSet by rw [a];exact ⟨(t 0).prop,hc⟩)
        (show Points hk p (t 1).val.rank.toZFSet by rw [b];exact ⟨(t 1).prop,hd⟩) he

end IU.CardinalFoundation.Silver
