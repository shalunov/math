import UpperRankSets
import IU13BEmbLevelsTotal
set_option autoImplicit false
set_option warningAsError true

namespace IU13B2.Dyadic.InternalTree.Loom
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
variable {M : ZFCModel.{0}} {κ H : M.obj}

namespace RankSets
variable (h : Inaccessible M κ) (v : levels M κ H)

theorem infinite_iff (x : (rankSets h v).obj) :
    (rankSets h v).InfiniteCard x ↔ M.InfiniteCard x.val := by
  constructor
  · rintro ⟨c,eq|lt⟩
    · exact ⟨(card_iff h v x).mp c,.inl (congrArg Subtype.val eq)⟩
    · exact ⟨(card_iff h v x).mp c,.inr lt⟩
  · rintro ⟨c,eq|lt⟩
    · exact ⟨(card_iff h v x).mpr c,.inl (Subtype.ext eq)⟩
    · exact ⟨(card_iff h v x).mpr c,.inr lt⟩

theorem next_of_ambient (a b : (rankSets h v).obj) (n : M.Next a.val b.val) :
    (rankSets h v).Next a b := by
  refine ⟨(card_iff h v b).mpr n.1,n.2.1,?_⟩
  intro c cc lt
  exact (n.2.2 c.val ((card_iff h v c).mp cc) lt).imp Subtype.ext id

theorem isAleph_K : (rankSets h v).IsAleph (rankSets h v).omegaOne (rankSets h v).K := by
  let S := rankSets h v
  have tr := v.trans h.1.1 (at_top _ _)
  obtain ⟨inf,f,mf,inc,roster⟩ := M.laws.K_spec
  have fr : M.mem f (M.app H κ) := rank_map_mem h v S.omegaOne.property S.K.property mf
  let f' : S.obj := ⟨f,fr⟩
  have read (i : S.obj) (hi : S.mem i S.omegaOne) :
      (S.app f' i).val = M.app f i.val :=
    app_val h v f' i (tr _ S.K.property _ (mf.2 _ hi).1)
  refine ⟨(infinite_iff h v S.K).mpr inf,f',(map_iff h v f' S.omegaOne S.K).mpr mf,?_,?_⟩
  · intro i j hi hj
    change M.mem i.val j.val ↔ M.mem (S.app f' i).val (S.app f' j).val
    rw [read i hi,read j hj]
    exact inc i.val j.val hi hj
  · intro c
    constructor
    · rintro ⟨ck,ic⟩
      obtain ⟨i,hi,eq⟩ := (roster c.val).mp ⟨ck,(infinite_iff h v c).mp ic⟩
      let i' : S.obj := ⟨i,tr _ S.omegaOne.property _ hi⟩
      exact ⟨i',hi,Subtype.ext ((read i' hi).trans eq)⟩
    · rintro ⟨i,hi,eq⟩
      have ce : M.app f i.val = c.val := (read i hi).symm.trans (congrArg Subtype.val eq)
      obtain ⟨ck,ic⟩ := (roster c.val).mpr ⟨i.val,hi,ce⟩
      exact ⟨ck,(infinite_iff h v c).mpr ic⟩

theorem inductive_iff (a : (rankSets h v).obj) :
    (rankSets h v).inductiveSet a ↔ M.inductiveSet a.val := by
  have tr := v.trans h.1.1 (at_top _ _)
  constructor
  · rintro ⟨e,n⟩
    refine ⟨e,fun x hx => ?_⟩
    let x' : (rankSets h v).obj := ⟨x,tr _ a.property _ hx⟩
    exact n x' hx
  · exact fun ⟨e,n⟩ => ⟨e,fun x hx => n x.val hx⟩

end RankSets

/-- The original actual inaccessible rank segment satisfies the full
nominal ZFC model vocabulary on the same membership relation. In
particular arbitrary first-order Replacement, well-orderability and the
original omega/aleph constants are not extra hypotheses. -/
theorem rank_ZFC (h : Inaccessible M κ) (v : levels M κ H) : (rankSets h v).ZFC := by
  let S := rankSets h v
  have tr := v.trans h.1.1 (at_top _ _)
  refine {
    ext := UpperDomain.ext tr
    empty_spec := fun a => M.laws.empty_spec a.val
    pair_spec := ?_
    union_spec := ?_
    power_spec := ?_
    infinity := ?_
    foundation := ?_
    separation := rank_separation v
    replacement := rank_replacement h v
    application := RankSets.app_law h v
    choice := ?_
    omegaOne_spec := RankSets.next_of_ambient h v S.omega S.omegaOne M.laws.omegaOne_spec
    omegaTwo_spec := RankSets.next_of_ambient h v S.omegaOne S.omegaTwo M.laws.omegaTwo_spec
    K_spec := RankSets.isAleph_K h v
  }
  · intro a b x
    change M.mem x.val (M.pair a.val b.val) ↔ x = a ∨ x = b
    exact (M.laws.pair_spec _ _ _).trans
      ⟨fun o => o.imp Subtype.ext Subtype.ext,fun o =>
        o.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩
  · intro a x
    change M.mem x.val (M.sUnion a.val) ↔ ∃ b : S.obj, S.mem b a ∧ S.mem x b
    exact (M.laws.union_spec _ _).trans
      ⟨fun ⟨b,hb,hxb⟩ => ⟨⟨b,tr _ a.property _ hb⟩,hb,hxb⟩,
        fun ⟨b,hb,hxb⟩ => ⟨b.val,hb,hxb⟩⟩
  · intro a x
    change M.mem x.val (M.power a.val) ↔ S.sub x a
    exact (M.laws.power_spec _ _).trans
      ⟨fun incl y hy => incl y.val hy,fun incl y hy =>
        incl ⟨y,tr _ x.property _ hy⟩ hy⟩
  · refine ⟨(RankSets.inductive_iff h v S.omega).mpr M.laws.infinity.1,?_⟩
    intro a ha x hx
    exact M.laws.infinity.2 a.val ((RankSets.inductive_iff h v a).mp ha) x.val hx
  · intro a neq
    exact UpperDomain.foundation S.empty.property a tr neq
  · intro a
    obtain ⟨b,f,bD,_,bo,mf,ij,su⟩ := rank_choice_witness h v a.property
    let b' : S.obj := ⟨b,bD⟩
    exact ⟨b',(RankSets.ordinal_iff h v b').mpr bo,
      (RankSets.equinum_iff h v a b').mpr ⟨f,mf,ij,su⟩⟩

noncomputable def rankModel (h : Inaccessible M κ) (v : levels M κ H) : ZFCModel.{0} :=
  { toSets := rankSets h v, laws := rank_ZFC h v }

@[simp] theorem rankModel_mem (h : Inaccessible M κ) (v : levels M κ H)
    (x y : (rankModel h v).obj) : (rankModel h v).mem x y ↔ M.mem x.val y.val := Iff.rfl

/-- Actual relative-rank model at every internally inaccessible κ. -/
theorem exists_rank_model (h : Inaccessible M κ) :
    ∃ H, ∃ v : levels M κ H, Nonempty (rankModel h v).obj := by
  obtain ⟨H,v⟩ := levels.exists_of_ordinal h.1.1
  exact ⟨H,v,⟨(rankModel h v).empty⟩⟩

end IU13B2.Dyadic.InternalTree.Loom

