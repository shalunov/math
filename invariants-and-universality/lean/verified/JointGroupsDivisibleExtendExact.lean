module
public import JointGroupsOneDivisibleExtendExact
public import JointGroupsCentralCorrectionExact
public import Mathlib.Order.Zorn

@[expose] public section
universe u v
namespace IU.Root.Ch17.JointGroups
noncomputable section

def addGraph {A : Type u} [AddCommGroup A] {D : Type v} [AddCommGroup D]
    (S : AddSubgroup A) (f : S →+ D) : AddSubgroup (A × D) :=
  (S.subtype.prod f).range

theorem addGraph_fst_injective {A : Type u} [AddCommGroup A] {D : Type v} [AddCommGroup D]
    (S : AddSubgroup A) (f : S →+ D) :
    Function.Injective ((AddMonoidHom.fst A D).comp (addGraph S f).subtype) := by
  rintro ⟨_,⟨a,rfl⟩⟩ ⟨_,⟨a',rfl⟩⟩ h
  have he : a = a' := Subtype.ext h
  subst a'
  rfl

theorem divisible_extend_subgroup {A : Type u} [AddCommGroup A] {D : Type v} [AddCommGroup D]
    [DivisibleBy D ℤ] (S : AddSubgroup A) (f : S →+ D) :
    ∃ g : A →+ D, ∀ a : S, g a = f a := by
  classical
  let fst := AddMonoidHom.fst A D
  let snd := AddMonoidHom.snd A D
  let Sg := addGraph S f
  let T : Set (AddSubgroup (A × D)) :=
    {K | Sg ≤ K ∧ Function.Injective (fst.comp K.subtype)}
  have hs : Sg ∈ T := ⟨le_rfl,addGraph_fst_injective S f⟩
  obtain ⟨K,_,hK⟩ := zorn_le_nonempty₀ T (by
    intro chain hc hdir c hc'
    have hmem {x : A × D} (hx : x ∈ sSup chain) : ∃ z ∈ chain, x ∈ z :=
      (AddSubgroup.mem_sSup_of_directedOn ⟨c,hc'⟩ hdir.directedOn).mp hx
    refine ⟨sSup chain,⟨(hc hc').1.trans (le_sSup hc'),?_⟩,fun z hz => le_sSup hz⟩
    intro x y h
    obtain ⟨X,hX,hx⟩ := hmem x.property
    obtain ⟨Y,hY,hy⟩ := hmem y.property
    obtain ⟨Z,hZ,hXZ,hYZ⟩ := hdir.directedOn X hX Y hY
    let x' : Z := ⟨x.val,hXZ hx⟩
    let y' : Z := ⟨y.val,hYZ hy⟩
    have he : x' = y' := (hc hZ).2 h
    exact Subtype.ext (congrArg (fun z : Z => z.val) he)) Sg hs
  have hbase : Sg ≤ K := hK.prop.1
  let p := fst.comp K.subtype
  let e : K ≃+ p.range := AddEquiv.ofBijective p.rangeRestrict
    ⟨fun x y h => hK.prop.2 (congrArg Subtype.val h),p.rangeRestrict_surjective⟩
  let g : p.range →+ D := snd.comp (K.subtype.comp e.symm.toAddMonoidHom)
  have g_pair (k : K) : g (p.rangeRestrict k) = k.val.2 := by
    change snd (K.subtype (e.symm (e k))) = _
    rw [e.symm_apply_apply]
    rfl
  have htop : p.range = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨L,hL,g',hx,hg'⟩ := divisible_extend_one p.range g x
    let Kg := addGraph L g'
    have hKK : K ≤ Kg := by
      intro k hk
      let kk : K := ⟨k,hk⟩
      refine ⟨AddSubgroup.inclusion hL (p.rangeRestrict kk),?_⟩
      change ((k.1,g' (AddSubgroup.inclusion hL (p.rangeRestrict kk))) : A × D) = k
      rw [hg',g_pair]
    have hKg : Kg ∈ T := ⟨hbase.trans hKK,addGraph_fst_injective L g'⟩
    have hm : Kg ≤ K := hK.le_of_ge hKg hKK
    have hgA : (x,g' ⟨x,hx⟩) ∈ K := hm ⟨⟨x,hx⟩,rfl⟩
    exact ⟨⟨(x,g' ⟨x,hx⟩),hgA⟩,rfl⟩
  let topIn : A →+ p.range := (AddMonoidHom.id A).codRestrict p.range
    (fun a => by rw [htop]; trivial)
  refine ⟨g.comp topIn,fun a => ?_⟩
  have hP : ((a : A),f a) ∈ K := hbase ⟨a,rfl⟩
  let k : K := ⟨((a : A),f a),hP⟩
  have he : topIn a = p.rangeRestrict k := Subtype.ext rfl
  change g (topIn a) = f a
  rw [he,g_pair]

theorem divisible_additive_extension {A : Type u} [AddCommGroup A] {D : Type v} [AddCommGroup D]
    [DivisibleBy D ℤ] {B : Type u} [AddCommGroup B] (e : A →+ B) (he : Function.Injective e)
    (f : A →+ D) : ∃ g : B →+ D, ∀ x, g (e x) = f x := by
  let m := AddEquiv.ofBijective e.rangeRestrict
    ⟨fun x y h => he (congrArg Subtype.val h),e.rangeRestrict_surjective⟩
  obtain ⟨g,hg⟩ := divisible_extend_subgroup e.range (f.comp m.symm.toAddMonoidHom)
  refine ⟨g,fun x => ?_⟩
  change g (m x).val = f x
  simpa only [AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,m.symm_apply_apply] using hg (m x)

theorem canRetractAbelian_of_divisible (C : Type u) [CommGroup C] [DivisibleBy (Additive C) ℤ] :
    CanRetractAbelian C := by
  intro B _ e he
  obtain ⟨g,hg⟩ := divisible_additive_extension e.toAdditive he (AddMonoidHom.id (Additive C))
  exact ⟨g.toMultiplicative, hg⟩

#print axioms divisible_additive_extension
#print axioms canRetractAbelian_of_divisible
end
end IU.Root.Ch17.JointGroups
