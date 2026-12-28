import UpperRankClosedAlgebra

set_option autoImplicit false
set_option warningAsError true

namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large

variable {M : ZFCModel.{0}} {κ H : M.obj} (h : Inaccessible M κ) (v : levels M κ H)
local notation "V" => rankModel h v
local notation "S" => rankSets h v

private theorem all_closed_bounds {n X Y U W D E : M.obj}
    (cu : codes M n X U) (cw : codes M n Y W)
    (gen : ∀ J, Closed M n X Y U W J → M.atPair J D E) :
    M.sub D U ∧ M.sub E W := by
  obtain ⟨J,jp⟩ := M.cartesian (M.power U) (M.power W)
  have j (A C : M.obj) : M.atPair J A C ↔ M.sub A U ∧ M.sub C W := by
    change M.mem (M.ordered A C) J ↔ _
    rw [jp]
    constructor
    · rintro ⟨a,c,ha,hc,eq⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
      exact ⟨(M.laws.power_spec _ _).mp ha,(M.laws.power_spec _ _).mp hc⟩
    · rintro ⟨a,c⟩
      exact ⟨_,_,(M.laws.power_spec _ _).mpr a,(M.laws.power_spec _ _).mpr c,rfl⟩
  apply (j _ _).mp (gen J ?_)
  constructor
  · intro _ _ _ _ A C ax
    exact (j _ _).mpr ⟨fun u hu => ax.elim (fun a => ((a.1 _).mp hu).1)
        (fun a => ((a.1 _).mp hu).1),
      fun u hu => ax.elim (fun a => ((a.2 _).mp hu).1) (fun a => ((a.2 _).mp hu).1)⟩
  · intro _ _ _ _ _ p q
    exact (j _ _).mpr ⟨fun u hu => ((p _).mp hu).1,fun u hu => ((q _).mp hu).1⟩
  · intro A C _ _ ac _ L R l r
    have ac' := (j A C).mp ac
    exact (j _ _).mpr ⟨fun u hu => ac'.1 _ ((l _).mp hu).1,fun u hu => ac'.2 _ ((r _).mp hu).1⟩
  · intro _ _ _ _ _ P Q p q
    refine (j _ _).mpr ⟨?_,?_⟩
    · intro s hs
      obtain ⟨_,_,rel⟩ := (p _).mp hs
      exact (cu _).mpr rel.1
    · intro s hs
      obtain ⟨_,_,rel⟩ := (q _).mp hs
      exact (cw _).mpr rel.1

private theorem rank_code_space (n X : (V).obj) {U : M.obj} (c : codes M n.val X.val U) :
    M.mem U (M.app H κ) := by
  obtain ⟨A,p⟩ := M.cartesian n.val X.val
  have ar := limit_rank_product_object h v n.property X.property p
  apply rank_subset_mem v (rank_power_mem h v ar)
  intro f hf
  have fm := (c _).mp hf
  apply (M.laws.power_spec _ _).mpr
  intro t ht
  obtain ⟨i,hi,e⟩ := fm.1 _ ht
  exact (p _).mpr ⟨i,_,hi,(fm.2 _ hi).1,e⟩

private theorem tuple_app_comparison {n X Y j s t : (V).obj}
    (m : M.Map j.val X.val Y.val)
    (ms : M.Map s.val n.val X.val) (mt : M.Map t.val n.val Y.val) :
    (∀ i, (V).mem i n → (V).app t i = (V).app j ((V).app s i)) ↔
    (∀ i, M.mem i n.val → M.app t.val i = M.app j.val (M.app s.val i)) := by
  have tr := v.trans h.1.1 (at_top _ _)
  have r (i : (V).obj) (hi : (V).mem i n) :
      ((V).app j ((V).app s i)).val = M.app j.val (M.app s.val i.val) := by
    have rx := ((map_iff h v s n X).mpr ms).2 _ hi
    exact (map_app_val h v m ((V).app s i) rx.1).trans
      (congrArg (M.app j.val) (map_app_val h v ms i hi))
  constructor
  · intro c i hi
    let i' : (V).obj := ⟨i,tr _ n.property _ hi⟩
    exact (map_app_val h v mt i' hi).symm.trans ((congrArg Subtype.val (c i' hi)).trans (r _ hi))
  · intro c i hi
    exact Subtype.ext ((map_app_val h v mt i hi).trans ((c _ hi).trans (r _ hi).symm))

/-- Full nominal elementarity is absolute when all three actual objects
(domain, target, embedding graph) belong to the original inaccessible
rank segment. This uses every internally finite arity and the original
least closed relation algebra, not only external standard formulas. -/
theorem original_elementary_iff (X Y j : (V).obj) :
    Elementary V X Y j ↔ Elementary M X.val Y.val j.val := by
  have tr := v.trans h.1.1 (at_top _ _)
  constructor
  · intro e
    have m := (map_iff h v j X Y).mp e.1
    refine ⟨m,(inj_iff h v m).mp e.2.1,?_⟩
    intro n hn U W cu cw D E gen s t su tw paths
    let n' : (V).obj := ⟨n,tr _ (rank_omega_mem h v) _ hn⟩
    let U' : (V).obj := ⟨U,rank_code_space h v n' X cu⟩
    let W' : (V).obj := ⟨W,rank_code_space h v n' Y cw⟩
    obtain ⟨du,ew⟩ := all_closed_bounds cu cw gen
    let D' : (V).obj := ⟨D,rank_subset_mem v U'.property du⟩
    let E' : (V).obj := ⟨E,rank_subset_mem v W'.property ew⟩
    let s' : (V).obj := ⟨s,tr _ U'.property _ su⟩
    let t' : (V).obj := ⟨t,tr _ W'.property _ tw⟩
    have c' : ∀ J, Closed V n' X Y U' W' J → (V).atPair J D' E' :=
      fun J Jc => gen J.val (ambient_closed_of_rank h v cu cw Jc)
    exact e.2.2 n' hn U' W' ((codes_iff h v n' X U').mpr cu)
      ((codes_iff h v n' Y W').mpr cw) D' E' c' s' t' su tw
      ((tuple_app_comparison h v m ((cu s).mp su) ((cw t).mp tw)).mpr paths)
  · intro e
    refine ⟨(map_iff h v j X Y).mpr e.1,(inj_iff h v e.1).mpr e.2.1,?_⟩
    intro n hn U W cu cw D E gen s t su tw paths
    have ca := (codes_iff h v n X U).mp cu
    have cb := (codes_iff h v n Y W).mp cw
    have c' : ∀ J, Closed M n.val X.val Y.val U.val W.val J → M.atPair J D.val E.val := by
      intro J Jc
      obtain ⟨K,hK,rel⟩ := rank_cut_of_ambient_closed h v cu cw Jc
      exact ((rel _ _).mp (gen K hK)).2.2
    exact e.2.2 n.val hn U.val W.val ca cb D.val E.val c' s.val t.val su tw
      ((tuple_app_comparison h v e.1 ((ca _).mp su) ((cb _).mp tw)).mp paths)

end IU13B2.Dyadic.InternalTree.Loom.RankSets
