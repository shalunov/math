import UpperRankModel
import IU13BWCoherence
set_option autoImplicit false
set_option warningAsError true

namespace IU13B2.Dyadic.InternalTree.Loom
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
variable {M : ZFCModel.{0}} {κ H : M.obj}

namespace RankSets
variable (h : Inaccessible M κ) (v : levels M κ H)

theorem sub_iff (a b : (rankSets h v).obj) :
    (rankSets h v).sub a b ↔ M.sub a.val b.val :=
  ⟨fun sub x hx => sub ⟨x,v.trans h.1.1 (at_top _ _) _ a.property _ hx⟩ hx,
    fun sub x hx => sub x.val hx⟩

theorem map_app_val {f a b : (rankSets h v).obj} (mf : M.Map f.val a.val b.val)
    (x : (rankSets h v).obj) (hx : M.mem x.val a.val) :
    ((rankSets h v).app f x).val = M.app f.val x.val :=
  app_val h v f x (v.trans h.1.1 (at_top _ _) _ b.property _ (mf.2 _ hx).1)

theorem inj_iff {f a b : (rankSets h v).obj} (mf : M.Map f.val a.val b.val) :
    (rankSets h v).InjOn f a ↔ M.InjOn f.val a.val := by
  have tr := v.trans h.1.1 (at_top _ _)
  constructor
  · intro inj x y hx hy eq
    let x' : (rankSets h v).obj := ⟨x,tr _ a.property _ hx⟩
    let y' : (rankSets h v).obj := ⟨y,tr _ a.property _ hy⟩
    exact congrArg Subtype.val (inj x' y' hx hy (Subtype.ext
      ((map_app_val h v mf x' hx).trans (eq.trans (map_app_val h v mf y' hy).symm))))
  · intro inj x y hx hy eq
    exact Subtype.ext (inj x.val y.val hx hy
      ((map_app_val h v mf x hx).symm.trans
        ((congrArg Subtype.val eq).trans (map_app_val h v mf y hy))))

theorem atMost_iff (a b : (rankSets h v).obj) :
    (rankSets h v).AtMost a b ↔ M.AtMost a.val b.val := by
  constructor
  · rintro ⟨f,mf,inj⟩
    have m := (map_iff h v f a b).mp mf
    exact ⟨f.val,m,(inj_iff h v m).mp inj⟩
  · rintro ⟨f,m,inj⟩
    let f' : (rankSets h v).obj := ⟨f,rank_map_mem h v a.property b.property m⟩
    exact ⟨f',(map_iff h v f' a b).mpr m,(inj_iff h v m).mpr inj⟩

theorem cofinality_down (a b : (rankSets h v).obj) (c : M.Cofinality a.val b.val) :
    (rankSets h v).Cofinality a b := by
  let S := rankSets h v
  have tr := v.trans h.1.1 (at_top _ _)
  refine ⟨(card_iff h v a).mpr c.1,?_,?_⟩
  · obtain ⟨f,mf,cof⟩ := c.2.1
    let f' : S.obj := ⟨f,rank_map_mem h v a.property b.property mf⟩
    refine ⟨f',(map_iff h v f' a b).mpr mf,?_⟩
    intro x hx
    obtain ⟨i,hi,w⟩ := cof x.val hx
    let i' : S.obj := ⟨i,tr _ a.property _ hi⟩
    refine ⟨i',hi,?_⟩
    have e := map_app_val h v (f := f') (a := a) (b := b) mf i' hi
    exact w.elim (fun z => .inl (Subtype.ext (z.trans e.symm))) (fun z => .inr (show M.mem x.val (S.app f' i').val from e.symm ▸ z))
  · rintro d da ⟨f,mf,cof⟩
    have m := (map_iff h v f d b).mp mf
    refine c.2.2 d.val da ⟨f.val,m,?_⟩
    intro x hx
    let x' : S.obj := ⟨x,tr _ b.property _ hx⟩
    obtain ⟨i,hi,w⟩ := cof x' hx
    have e := map_app_val h v m i hi
    exact ⟨i.val,hi,w.elim (fun q => .inl ((congrArg Subtype.val q).trans e))
      (fun q => .inr (e ▸ q))⟩

end RankSets

theorem inaccessible_in_rank (h : Inaccessible M κ) (v : levels M κ H)
    (δ : (rankModel h v).obj) (id : Inaccessible M δ.val) :
    Inaccessible (rankModel h v) δ := by
  let S := rankSets h v
  have tr := v.trans h.1.1 (at_top _ _)
  refine ⟨(RankSets.card_iff h v δ).mpr id.1,id.2.1,
    RankSets.cofinality_down h v δ δ id.2.2.1,?_⟩
  intro a ha
  obtain ⟨b,hb,p⟩ := id.2.2.2 a.val ha
  let b' : S.obj := ⟨b,tr _ δ.property _ hb⟩
  exact ⟨b',hb,(RankSets.atMost_iff h v (S.power a) b').mpr p⟩

/-- The actual lower portion of the original hierarchy is a rank-model
object, satisfies the original levels predicate internally, and reads
back the identical ambient level at each index. -/
theorem rank_levels_down (h : Inaccessible M κ) (v : levels M κ H)
    (θ : (rankModel h v).obj) (θκ : M.mem θ.val κ) :
    ∃ G, levels (rankModel h v) θ G ∧
      ∀ i, (rankModel h v).mem i ((rankModel h v).succ θ) →
        ((rankModel h v).app G i).val = M.app H i.val := by
  let S := rankSets h v
  let W := M.app H (M.succ θ.val)
  have tr := v.trans h.1.1 (at_top _ _)
  have suc := inaccessible_succ_mem h θκ
  have Wκ : M.mem W (M.app H κ) :=
    (v.2 _ (at_top _ _) _).mpr ⟨M.succ θ.val,suc,fun _ m => m⟩
  obtain ⟨F,lF⟩ := v.restrict h.1.1 θκ
  obtain ⟨Y,mF⟩ := lF.1
  have same (i : M.obj) (hi : M.mem i (M.succ θ.val)) :
      M.app F i = M.app H i :=
    (v.agree lF h.1.1 (below_top θκ) hi).symm
  have m : M.Map F (M.succ θ.val) W := ⟨mF.1,fun i hi => by
    have m' := mF.2 i hi
    have ins : M.mem (M.app F i) W := by
      rw [same i hi]
      exact (v.2 _ (below_top suc) _).mpr ⟨i,hi,fun _ m => m⟩
    exact ⟨ins,m'.2⟩⟩
  let W' : S.obj := ⟨W,Wκ⟩
  let G : S.obj := ⟨F,rank_map_mem h v (S.succ θ).property Wκ m⟩
  have rd (i : S.obj) (hi : S.mem i (S.succ θ)) :
      (S.app G i).val = M.app H i.val :=
    (RankSets.map_app_val h v (a := S.succ θ) (b := W') (f := G) m i hi).trans (same _ hi)
  refine ⟨G,⟨⟨W',(RankSets.map_iff h v G (S.succ θ) W').mpr m⟩,?_⟩,rd⟩
  intro a ha x
  have a_lt : M.mem a.val (M.succ κ) :=
    below_top (below_le h.1.1 (below_top suc) ha)
  change M.mem x.val (S.app G a).val ↔ ∃ b : S.obj, S.mem b a ∧ S.sub x (S.app G b)
  rw [rd a ha,v.2 _ a_lt]
  constructor
  · rintro ⟨b,hb,sb⟩
    let b' : S.obj := ⟨b,tr _ a.property _ hb⟩
    have bd' : S.mem b' (S.succ θ) := (M.mem_succ _ _).mpr (.inl
      (below_le (ord_mem h.1.1 θκ) ha hb))
    refine ⟨b',hb,(RankSets.sub_iff h v x (S.app G b')).mpr ?_⟩
    rw [rd b' bd']
    exact sb
  · rintro ⟨b,hb,sb⟩
    have bd : S.mem b (S.succ θ) := below_top (below_le (ord_mem h.1.1 θκ) ha hb)
    refine ⟨b.val,hb,?_⟩
    have e := (RankSets.sub_iff h v x (S.app G b)).mp sb
    rwa [rd b bd] at e

end IU13B2.Dyadic.InternalTree.Loom

