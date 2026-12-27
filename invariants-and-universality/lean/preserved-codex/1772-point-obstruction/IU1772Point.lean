import IU1772Relative
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1400000
universe u
namespace MixedBV.Ground.Relative
open IUActualGroundForcing ZFSet Cardinal Order SparseSpectrum EastonBV
variable {M D L V S T E J x y z : ZFSet.{u}}

theorem ord_shape (a : Ordinal.{u}) : OrdinalSet (ord a) := by
  have tr (b : Ordinal.{u}) : ∀ r ∈ ord b, ∀ s ∈ r, s ∈ ord b := by
    intro r hr s hs
    obtain ⟨i,rfl⟩ := (Stage.ordinal_elements _ _).mp hr
    obtain ⟨j,rfl⟩ := (Stage.ordinal_elements i.toOrd.val _).mp hs
    exact mk_mem_iff.mpr (ordPreset_mem_of_lt (j.toOrd.property.trans i.toOrd.property))
  refine ⟨tr a,?_,?_⟩
  · intro r hr
    obtain ⟨i,rfl⟩ := (Stage.ordinal_elements _ _).mp hr
    exact tr i.toOrd.val
  · intro r hr s hs
    obtain ⟨i,rfl⟩ := (Stage.ordinal_elements _ _).mp hr
    obtain ⟨j,rfl⟩ := (Stage.ordinal_elements _ _).mp hs
    rcases lt_trichotomy i j with h|h|h
    · exact .inl ((listed_lt a).mpr h)
    · exact .inr (.inl (congrArg (atOrd a) h))
    · exact .inr (.inr ((listed_lt a).mpr h))

theorem ord_initial (M : ZFSet.{u}) (v : Cardinal.{u}) : Initial M (ord v.ord) := by
  refine ⟨ord_shape _,?_⟩
  rintro r hr ⟨F,_,h⟩
  obtain ⟨i,rfl⟩ := (Stage.ordinal_elements _ _).mp hr
  obtain ⟨f,e⟩ := list_function (a := v.ord) (b := i.toOrd.val) h.1
  have inj : Function.Injective f := by
    intro a b eq
    have k := e a
    rw [eq] at k
    exact listed_inj _ (h.2 _ _ _ k (e b))
  have le := mk_le_of_injective inj
  rw [mk_ord_toType,mk_toType] at le
  exact (Cardinal.lt_ord.mp i.toOrd.property).not_ge le

theorem next_sub (h : Next M x y) (i : Initial M z) (l : x ∈ z) : y ⊆ z := by
  have le : y.rank ≤ z.rank :=
    le_of_not_gt fun e => h.2.2 z (ordinal_lt i.1 h.2.1.1 e) ⟨l,i⟩
  exact fun t ht => ordinal_lt (h.2.1.1.sub ht) i.1 ((rank_lt_of_mem ht).trans_le le)

theorem next_eq (h : Next M x y) (k : Next M x z) : y = z :=
  ZFSet.ext fun _ => ⟨fun e => next_sub h k.2.1 k.1 e,fun e => next_sub k h.2.1 h.1 e⟩

variable {κ : Cardinal.{u}} {A : GroundScale κ 0}

theorem first_bound (i : Index κ) (h : Next M D x)
    (e : Index κ ≃ ↥D) : x ⊆ ord (A.ν i).ord := by
  have o := ord_initial M (A.ν i)
  apply next_sub h o
  by_contra bad
  have le := le_of_not_gt (fun k => bad (ordinal_lt (h.2.1.1.sub h.1) o.1 k))
  let f : (A.ν i).ord.ToType → Index κ := fun t =>
    e.symm ⟨atOrd _ t,ordinal_lt (o.1.sub (listed _ t)) (h.2.1.1.sub h.1)
      ((rank_lt_of_mem (listed _ t)).trans_le le)⟩
  have inj : Function.Injective f := fun _ _ eq =>
    listed_inj _ (congrArg Subtype.val (e.symm.injective eq))
  have k := mk_le_of_injective inj
  rw [show #(Index κ) = κ.ord.cof from mk_ord_toType _,mk_ord_toType] at k
  exact (A.width i).not_ge k

theorem point_obstruction
    (d : ∀ i, Factor (A.ν i)) (i : Index κ)
    (hκ : κ.IsSingular) (gch : (2 : Cardinal) ^ A.ν i = succ (A.ν i))
    (h : Contains (ProductOrder d) M) (b : GroundZF M)
    {G : Set (stage h).forcing.Conditions} (g : Generic (stage h).forcing G)
    (a : Hyp M D L) (hv : V ∈ M) (v : Scale M D L V) (t : Table M D L V S T E J)
    (e : Index κ ≃ ↥D) (inc : ∀ j k, j < k → (e j).val ∈ (e k).val)
    (site : pair (e i).val x ∈ V) (first : Next M D x) (eta : pair (e i).val z ∈ E)
    {C F : ZFSet.{u}} (small : Below M C z) (map : IsFunc (stage h).forcing.carrier C F)
    (reads : ∀ p q : ProductOrder d, ∀ c, pair ((stage h).iso p).val c ∈ F →
      pair ((stage h).iso q).val c ∈ F → p i = q i) :
    ¬ (¬ Forbidden b (stage h).forcing G ∧ ∃ p ∈ G, Force (stage h).forcing p
      (triple (Code.old b (stage h).forcing a.index) (Code.old b (stage h).forcing hv)
        (Code.old b (stage h).forcing t.selected.1)) (displayCode (ground_space (stage h).forcing b))) := by
  classical
  intro goal
  obtain ⟨_,row,tab,o,_,_,all⟩ :=
    (target_iff b g a.index a.bound hv v t).mpr goal
  have hi := (e i).property
  have xl := (pair_mem_prod.mp (row.1.1.1 site)).2
  have xm := (stage h).forcing.down a.bound xl
  have xn := ground_subset_extension (stage h).forcing (b.basic.checkFragment (stage h).forcing) g xm
  have inf : Infinite (extension (stage h).forcing G) x := by
    refine ⟨(row.1.2.1 _ hi x xl site).2.1,fun fin => ?_⟩
    obtain ⟨r,hr,k⟩ := fin.2.2 D first.1 ⟨_,hi,rfl⟩
    obtain ⟨j,eq⟩ := e.surjective ⟨r,hr⟩
    have eqr : (e j).val = r := congrArg Subtype.val eq
    subst r
    have hd := Ordinal.aleph0_le_cof_iff.2
      (Ordinal.one_lt_cof_iff.2 (isSuccLimit_ord hκ.aleph0_le))
    let : NoMaxOrder (Index κ) := Cardinal.noMaxOrder hd
    obtain ⟨l,lt⟩ := exists_gt j
    have step := inc j l lt
    rcases k.2.2 _ (e l).property with u|u
    · exact mem_asymm step u
    · exact mem_irrefl _ (u ▸ step)
  obtain ⟨s,_,ns,w,_⟩ := (all x xn).1 inf
  obtain ⟨r,_,nr,pow⟩ := w ⟨_,hi,site⟩
  obtain ⟨y,hy,_⟩ := tab.tau.2.1.2 _ hi
  have yl := (pair_mem_prod.mp (tab.tau.2.1.1 hy)).2
  have zl := (pair_mem_prod.mp (tab.eta.2.1.1 eta)).2
  obtain rfl := next_eq ns ((tab.tau.2.2 _ hi x xl site y yl).mp hy)
  obtain rfl := next_eq nr ((tab.eta.2.2 _ hi _ yl hy z zl).mp eta)
  obtain ⟨B,hB,sub,H,_,funH,onto⟩ := pow
  obtain ⟨K,_,inj⟩ := small
  let p : ProductOrder d := fun j => Classical.choice (d j).nonempty
  let put : (d i).carrier → ProductOrder d := Function.update p i
  have pick (u : (d i).carrier) :
      ∃ c, pair ((stage h).iso (put u)).val c ∈ F ∧
      ∃ k, pair c k ∈ K ∧ ∃ Y ∈ B, pair Y k ∈ H := by
    obtain ⟨c,hc,_⟩ := map.2 _ ((stage h).iso (put u)).property
    obtain ⟨k,hk,_⟩ := inj.1.2 c (pair_mem_prod.mp (map.1 hc)).2
    exact ⟨c,hc,k,hk,onto k (pair_mem_prod.mp (inj.1.1 hk)).2⟩
  choose c hc k hk Y hy he using pick
  have bound (u) : Y u ⊆ ord (A.ν i).ord := by
    have inside := extension_transitive (stage h).forcing G hB (hy u)
    exact fun q hq => first_bound (A := A) i first e ((sub _ inside).mp (hy u) q hq)
  have one : Function.Injective (fun u => Stage.bits (A.ν i).ord (Y u)) := by
    intro u w eq
    have ew := he w
    rw [← Stage.bits_inj _ (bound u) (bound w) eq] at ew
    have ek := (funH.1.2 _ (hy u)).unique (he u) ew
    have hw := hk w
    rw [← ek] at hw
    have ec := inj.2 _ _ _ (hk u) hw
    have hw' := hc w
    rw [← ec] at hw'
    simpa only [put,Function.update_self] using reads _ _ _ (hc u) hw'
  have le := mk_le_of_injective one
  rw [(d i).size,mk_set,mk_ord_toType,gch] at le
  exact (lt_succ _).not_ge le

end MixedBV.Ground.Relative
