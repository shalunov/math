import UpperRankOldCard
set_option autoImplicit false
set_option warningAsError true

namespace IU13B2.Dyadic.InternalTree.Loom
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large

variable {M : ZFCModel.{0}} {κ H : M.obj}

/-- The literal actual Vκ as a `Sets` structure, retaining the ambient
ordinal constants. Application outside a genuine functional graph returns
empty only when the ambient default does not belong to the rank. -/
noncomputable def rankSets (h : Inaccessible M κ) (v : levels M κ H) : Sets.{0} := by
  classical
  let D := M.app H κ
  have empty : M.mem M.empty D :=
    v.ordinals h.1.1 (at_top _ _) _ (h.1.1.1 _ h.2.1 _ M.laws.infinity.1.1)
  exact {
    obj := UpperDomain M D
    mem := UpperDomain.rel
    empty := ⟨M.empty,empty⟩
    pair := fun a b => ⟨M.pair a.val b.val,rank_pair_mem h v a.property b.property⟩
    sUnion := fun a => ⟨M.sUnion a.val,rank_union_mem h v a.property⟩
    power := fun a => ⟨M.power a.val,rank_power_mem h v a.property⟩
    app := fun f x => if m : M.mem (M.app f.val x.val) D then ⟨M.app f.val x.val,m⟩ else ⟨M.empty,empty⟩
    omega := ⟨M.omega,rank_omega_mem h v⟩
    omegaOne := ⟨M.omegaOne,v.ordinals h.1.1 (at_top _ _) _ h.one⟩
    omegaTwo := ⟨M.omegaTwo,v.ordinals h.1.1 (at_top _ _) _ h.two⟩
    K := ⟨M.K,v.ordinals h.1.1 (at_top _ _) _ (inaccessible_K_mem h)⟩
  }

namespace RankSets
variable (h : Inaccessible M κ) (v : levels M κ H)

@[simp] theorem mem_val (a b : (rankSets h v).obj) :
    (rankSets h v).mem a b ↔ M.mem a.val b.val := Iff.rfl

@[simp] theorem ordered_val (a b : (rankSets h v).obj) :
    ((rankSets h v).ordered a b).val = M.ordered a.val b.val := rfl

@[simp] theorem succ_val (a : (rankSets h v).obj) :
    ((rankSets h v).succ a).val = M.succ a.val := rfl

@[simp] theorem atPair_val (f a b : (rankSets h v).obj) :
    (rankSets h v).atPair f a b ↔ M.atPair f.val a.val b.val := Iff.rfl

theorem app_val (f a : (rankSets h v).obj)
    (y : M.mem (M.app f.val a.val) (M.app H κ)) :
    ((rankSets h v).app f a).val = M.app f.val a.val := by
  classical
  simp [rankSets, y]

theorem pair_range_in (f : (rankSets h v).obj) {x y : M.obj}
    (e : M.atPair f.val x y) : M.mem y (M.app H κ) := by
  have tr := v.trans h.1.1 (at_top _ _)
  have od := tr _ f.property _ e
  have p : M.mem (M.pair x y) (M.ordered x y) :=
    (M.laws.pair_spec _ _ _).mpr (.inr rfl)
  exact tr _ (tr _ od _ p) _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl))

theorem app_law (f x y : (rankSets h v).obj) (p : (rankSets h v).atPair f x y)
    (u : ∀ z, (rankSets h v).atPair f x z → z = y) :
    (rankSets h v).app f x = y := by
  have e : M.app f.val x.val = y.val := M.laws.application _ _ _ p (fun z hz =>
    congrArg Subtype.val (u ⟨z,pair_range_in h v f hz⟩ hz))
  exact Subtype.ext ((app_val h v f x (e.symm ▸ y.property)).trans e)

theorem map_iff (f a b : (rankSets h v).obj) :
    (rankSets h v).Map f a b ↔ M.Map f.val a.val b.val := by
  have tr := v.trans h.1.1 (at_top _ _)
  constructor
  · intro mf
    have read (x : (rankSets h v).obj) (hx : (rankSets h v).mem x a) :
        M.app f.val x.val = ((rankSets h v).app f x).val := by
      apply M.laws.application _ _ _ (mf.2 _ hx).2
      intro z hz
      let w : (rankSets h v).obj := ⟨M.ordered x.val z,tr _ f.property _ hz⟩
      obtain ⟨u,_,eq⟩ := mf.1 w hz
      have t : M.ordered x.val z = M.ordered u.val ((rankSets h v).app f u).val :=
        congrArg Subtype.val eq
      obtain ⟨e,k⟩ := ordered_inj (M := M) t
      rw [show x = u from Subtype.ext e]
      exact k
    constructor
    · intro t ht
      let w : (rankSets h v).obj := ⟨t,tr _ f.property _ ht⟩
      obtain ⟨x,hx,e⟩ := mf.1 w ht
      have z : t = M.ordered x.val ((rankSets h v).app f x).val := congrArg Subtype.val e
      exact ⟨x.val,hx,z.trans (congrArg (M.ordered x.val) (read x hx).symm)⟩
    · intro x hx
      let x' : (rankSets h v).obj := ⟨x,tr _ a.property _ hx⟩
      have w := mf.2 x' hx
      have e : M.app f.val x = ((rankSets h v).app f x').val := read x' hx
      rw [e]
      exact w
  · intro mf
    have read (x : (rankSets h v).obj) (hx : (rankSets h v).mem x a) :
        ((rankSets h v).app f x).val = M.app f.val x.val :=
      app_val h v f x (tr _ b.property _ (mf.2 _ hx).1)
    constructor
    · intro t ht
      obtain ⟨x,hx,e⟩ := mf.1 t.val ht
      let x' : (rankSets h v).obj := ⟨x,tr _ a.property _ hx⟩
      refine ⟨x',hx,Subtype.ext ?_⟩
      exact e.trans (congrArg (M.ordered x) (read x' hx).symm)
    · intro x hx
      have e := read x hx
      have p := mf.2 x.val hx
      change M.mem ((rankSets h v).app f x).val b.val ∧
        M.atPair f.val x.val ((rankSets h v).app f x).val
      rw [e]
      exact p

theorem equinum_iff (a b : (rankSets h v).obj) :
    (rankSets h v).Equinum a b ↔ M.Equinum a.val b.val := by
  have tr := v.trans h.1.1 (at_top _ _)
  constructor
  · rintro ⟨f,mf,ij,su⟩
    have m := (map_iff h v f a b).mp mf
    have read (x : (rankSets h v).obj) (hx : M.mem x.val a.val) :=
      app_val h v f x (tr _ b.property _ (m.2 _ hx).1)
    refine ⟨f.val,m,?_,?_⟩
    · intro x y hx hy eq
      let x' : (rankSets h v).obj := ⟨x,tr _ a.property _ hx⟩
      let y' : (rankSets h v).obj := ⟨y,tr _ a.property _ hy⟩
      exact congrArg Subtype.val (ij x' y' hx hy (Subtype.ext
        ((read x' hx).trans (eq.trans (read y' hy).symm))))
    · intro y hy
      obtain ⟨x,hx,r⟩ := su ⟨y,tr _ b.property _ hy⟩ hy
      exact ⟨x.val,hx,(read x hx).symm.trans (congrArg Subtype.val r)⟩
  · rintro ⟨f,mf,ij,su⟩
    let f' : (rankSets h v).obj := ⟨f,rank_map_mem h v a.property b.property mf⟩
    have read (x : (rankSets h v).obj) (hx : M.mem x.val a.val) :=
      app_val h v f' x (tr _ b.property _ (mf.2 _ hx).1)
    refine ⟨f',(map_iff h v f' a b).mpr mf,?_,?_⟩
    · intro x y hx hy eq
      exact Subtype.ext (ij x.val y.val hx hy
        ((read x hx).symm.trans ((congrArg Subtype.val eq).trans (read y hy))))
    · intro y hy
      obtain ⟨x,hx,r⟩ := su y.val hy
      let x' : (rankSets h v).obj := ⟨x,tr _ a.property _ hx⟩
      exact ⟨x',hx,Subtype.ext ((read x' hx).trans r)⟩

theorem ordinal_iff (a : (rankSets h v).obj) :
    (rankSets h v).Ordinal a ↔ M.Ordinal a.val := by
  have aux := UpperDomain.ordinal_iff (v.trans h.1.1 (at_top _ _)) a
  constructor
  · rintro ⟨tr,sub,lin⟩
    exact aux.mp ⟨fun x y hx hy => tr x hx y hy,fun x hx y z hy hz =>
      sub x hx y hy z hz,lin⟩
  · intro o
    obtain ⟨tr,sub,lin⟩ := aux.mpr o
    exact ⟨fun x hx y hy => tr x y hx hy,fun x hx y hy z hz =>
      sub x hx y z hy hz,lin⟩

theorem card_iff (a : (rankSets h v).obj) :
    (rankSets h v).Card a ↔ M.Card a.val := by
  constructor
  · rintro ⟨o,c⟩
    refine ⟨(ordinal_iff h v a).mp o,fun x hx eq => ?_⟩
    let x' : (rankSets h v).obj := ⟨x,v.trans h.1.1 (at_top _ _) _ a.property _ hx⟩
    exact c x' hx ((equinum_iff h v x' a).mpr eq)
  · rintro ⟨o,c⟩
    exact ⟨(ordinal_iff h v a).mpr o,fun x hx eq =>
      c x.val hx ((equinum_iff h v x a).mp eq)⟩

end RankSets
end IU13B2.Dyadic.InternalTree.Loom

