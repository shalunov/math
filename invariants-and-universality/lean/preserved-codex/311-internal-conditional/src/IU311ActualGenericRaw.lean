import IU311InternalPrefixTable
import IU311ActualCompactDonor

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 5000

def poolPrefix (v : N M) := if v = 0 then 0 else lo (pred v)

theorem poolPrefix_num {Γ : Type u} {A : Ctx M Γ} {v : Γ → N M} (hv : Num A v) :
    Num A (fun s => poolPrefix (v s)) :=
  Num.cond (hv.eq (Num.const 0)) (Num.const 0) hv.pred.lo

def coreReal (M : Model.{u}) (f : M.obj) (a : Real M) := view M (read M f a.v)
def taggedCore (M : Model.{u}) (f : M.obj) (v : N M) (a : Real M) :=
  coreReal M f (prependReal (prefixTag v) a)
def physicalPool (M : Model.{u}) (f : M.obj) (v : N M) (a : Real M) :=
  prependReal (poolPrefix v) (taggedCore M f v a)

theorem coreReal_valid {f : M.obj} (hf : EmbedsCantor M f) (a : Real M) :
    (coreReal M f a).v = read M f a.v := by
  have h := hf.2.2.1 _ ((real_iff M _).mpr ⟨a,rfl⟩)
  obtain ⟨b,hb⟩ := (real_iff _ _).mp h
  unfold coreReal
  rw [hb,view_eq]

theorem coreReal_injective {f : M.obj} (hf : EmbedsCantor M f) {a b : Real M}
    (h : coreReal M f a = coreReal M f b) : a = b := by
  have e := congrArg Real.v h
  rw [coreReal_valid hf a,coreReal_valid hf b] at e
  exact Real.ext (hf.2.1 _ _ ((real_iff _ _).mpr ⟨a,rfl⟩) ((real_iff _ _).mpr ⟨b,rfl⟩) e)

theorem coreReal_continuous {f : M.obj} (hf : EmbedsCantor M f) (a : Real M) (n : N M) :
    ∃ m : N M, ∀ b : Real M, IU821FO.Agree a b m →
      IU821FO.Agree (coreReal M f a) (coreReal M f b) n := by
  obtain ⟨m,step⟩ := hf.2.2.2 _ ((real_iff _ _).mpr ⟨a,rfl⟩) n
  refine ⟨m,fun b hb i hi => ?_⟩
  have param (j : N M) (hj : j < m) : M.mem j.v a.v ↔ M.mem j.v b.v :=
    by
      have e : bit a j = 1 ↔ bit b j = 1 := by rw [hb j hj]
      exact IU821FO.bit_one.symm.trans (e.trans IU821FO.bit_one)
  have h := step b.v ((real_iff _ _).mpr ⟨b,rfl⟩) param i hi
  rw [← coreReal_valid hf a,← coreReal_valid hf b] at h
  unfold bit
  simp only [h]

theorem taggedCore_unique {f : M.obj} (hf : EmbedsCantor M f) {v w : N M} {a b : Real M}
    (h : taggedCore M f v a = taggedCore M f w b) : v = w ∧ a = b := by
  have hh := coreReal_injective hf h
  have nv : v = w := Classical.byContradiction fun ne => prefixTag_disjoint ne
    (prepend_in_cyl _ a) (hh.symm ▸ prepend_in_cyl (prefixTag w) b)
  subst w
  exact ⟨rfl,prepend_injective _ hh⟩

theorem vTaggedCore {Γ : Type u} {A : Ctx M Γ} (f : M.obj) {v : Γ → N M} {r : Γ → Real M}
    (hv : Num A v) (hr : RV A r) : RV A (fun a => taggedCore M f (v a) (r a)) :=
  RV.view ((V.const f).rd (prepend_rv (prefixTag_rv hv) hr).v)

theorem vPhysicalPool {Γ : Type u} {A : Ctx M Γ} (f : M.obj) {v : Γ → N M} {r : Γ → Real M}
    (hv : Num A v) (hr : RV A r) : RV A (fun a => physicalPool M f (v a) (r a)) :=
  prepend_rv (poolPrefix_num hv) (vTaggedCore f hv hr)

def poolMap (M : Model.{u}) (f : M.obj) (v : N M) :=
  tab M (Cantor M) (fun x => (physicalPool M f v (view M x)).v)

theorem poolMap_read (f : M.obj) (v : N M) (a : Real M) :
    read M (poolMap M f v) a.v = (physicalPool M f v a).v := by
  have d := (vPhysicalPool f (Num.const v) (RV.view (V.root M))).v
  have h := (tab_spec _ d).2 a.v ((real_iff _ _).mpr ⟨a,rfl⟩)
  rwa [view_eq] at h

theorem vPoolMap {Γ : Type u} {A : Ctx M Γ} (f : M.obj) {v : Γ → N M} (hv : Num A v) :
    V A (fun a => poolMap M f (v a)) :=
  vTab (V.const _) (vPhysicalPool f hv.up (RV.view (V.last A))).v

theorem poolMap_embeds {f : M.obj} (hf : EmbedsCantor M f) (v : N M) :
    EmbedsCantor M (poolMap M f v) := by
  refine ⟨(tab_spec _ (vPhysicalPool f (Num.const v) (RV.view (V.root M))).v).1,?_,?_,?_⟩
  · intro x y hx hy e
    obtain ⟨a,rfl⟩ := (real_iff _ _).mp hx
    obtain ⟨b,rfl⟩ := (real_iff _ _).mp hy
    rw [poolMap_read,poolMap_read] at e
    exact congrArg Real.v (taggedCore_unique hf
      (prepend_injective (poolPrefix v) (Real.ext e))).2
  · intro x hx
    obtain ⟨a,rfl⟩ := (real_iff _ _).mp hx
    rw [poolMap_read]
    exact (real_iff _ _).mpr ⟨_,rfl⟩
  · intro x hx n
    obtain ⟨a,rfl⟩ := (real_iff _ _).mp hx
    obtain ⟨m,mm⟩ := coreReal_continuous hf (prependReal (prefixTag v) a) n
    refine ⟨m,fun y hy h i hi => ?_⟩
    obtain ⟨b,rfl⟩ := (real_iff _ _).mp hy
    have abr : IU821FO.Agree a b m := fun j hj => by
      unfold bit
      simp only [h j hj]
    have prep := (prepend_agree (prefixTag v) abr).mono (leQ _ _)
    have tagged := mm (prependReal (prefixTag v) b) prep
    have phys := ((prepend_agree (poolPrefix v) tagged).mono (leQ _ _)) i hi
    rw [poolMap_read,poolMap_read]
    have e : bit (physicalPool M f v a) i = 1 ↔ bit (physicalPool M f v b) i = 1 := by
      unfold physicalPool taggedCore
      rw [phys]
    exact IU821FO.bit_one.symm.trans (e.trans IU821FO.bit_one)

theorem prefix_word_reaches (v : N M) (a : Real M) (n : N M) (i : Real M)
    (eq : poolPrefix v = IU821FO.Cyl a n) :
    IU821FO.Agree a (prependReal (poolPrefix v) i) n := by
  have h := prepend_in_cyl (poolPrefix v) i
  have hr : IU821FO.InCyl (prependReal (poolPrefix v) i) (IU821FO.Cyl a n) := eq ▸ h
  exact IU821FO.agreeCyl hr

theorem pool_near (f : M.obj) (x : Real M) (n l : N M) :
    ∃ j, l ≤ j ∧ ∀ y, M.mem y (Cantor M) → Near M n x.v (read M (poolMap M f (S j)) y) := by
  let w := IU821FO.Cyl x n
  let j := cp w l
  refine ⟨j,cpR _ _,fun y hy i hi => ?_⟩
  obtain ⟨a,rfl⟩ := (real_iff _ _).mp hy
  rw [poolMap_read]
  have eq : poolPrefix (S j) = w := by rw [poolPrefix,ite_eq_right (sn _),pred_s,lo_cp]
  have e := prefix_word_reaches (S j) x n (taggedCore M f (S j) a) eq i hi
  have ee : bit x i = 1 ↔ bit (physicalPool M f (S j) a) i = 1 := by
    change bit x i = 1 ↔ bit (prependReal (poolPrefix (S j)) (taggedCore M f (S j) a)) i = 1
    rw [e]
  exact IU821FO.bit_one.symm.trans (ee.trans IU821FO.bit_one)
/-- Move the finite raw tests to the exact physical prefix-rescaled
Cantor pools, using the unchanged nominal Mycielski test table. -/
theorem generic_pool_rows {W P f : M.obj} (g : IU622F.Generic M (prefixTable M W) P)
    (core : ∀ x, M.mem x (Cantor M) → M.mem (IU622F.cantor (view M (read M f x))) P)
    (m j : N M) (v : Fn M) (a : N M → Real M)
    (vv : Num (base M) (fun r => v (asN M r))) (av : RV (base M) (fun r => a (asN M r)))
    (inj : ∀ i k, i < S m → k < S m → taggedCore M f (v i) (a i) = taggedCore M f (v k) (a k) → i = k) :
    ∃ box, IU622F.Cell W m j box ∧ ∀ i, i < S m →
      IU821FO.InCyl (physicalPool M f (v i) (a i)) (look box i) := by
  let ev (i : N M) := taggedCore M f (v i) (a i)
  have hv : V (base M) (fun r => IU622F.cantor (ev (asN M r))) :=
    (vTaggedCore f vv av).bit.graph
  obtain ⟨t,ht,tt⟩ := map_exists (S m).v hv
  have te (i : N M) (hi : i < S m) : read M t i.v = IU622F.cantor (ev i) := by
    rw [tt _ hi,asN_v]
  have core' (i) : M.mem (IU622F.cantor (ev i)) P :=
    core _ ((real_iff _ _).mpr ⟨prependReal (prefixTag (v i)) (a i),rfl⟩)
  have hm : (IU622F.native M).Map t (S m).v P := by
    refine ⟨?_,?_⟩
    · intro z hz
      exact (ht _).mp hz
    · intro r hr
      let i : N M := ⟨r,bounded_nat (S m) _ hr⟩
      have hi : i < S m := hr
      have e := te i hi
      change read M t r = IU622F.cantor (ev i) at e
      refine ⟨?_,(ht _).mpr ⟨r,hr,rfl⟩⟩
      change M.mem (read M t r) P
      rw [e]
      exact core' i
  have it : (IU622F.native M).InjOn t (S m).v := by
    intro r s hr hs h
    let i : N M := ⟨r,bounded_nat (S m) _ hr⟩
    let k : N M := ⟨s,bounded_nat (S m) _ hs⟩
    change read M t i.v = read M t k.v at h
    rw [te i hr,te k hs] at h
    have e := congrArg (IU622F.realOf M) h
    rw [IU622F.real_cantor,IU622F.real_cantor] at e
    exact congrArg N.v (inj i k hr hs e)
  have prefs : Inside (fun i => poolPrefix (v i)) := graph_exists (poolPrefix_num vv)
  let q := IU823FO.tab (S m) (fun i => poolPrefix (v i))
  obtain ⟨box,hbox,fill⟩ := g m (cp j q) t hm it
  have fbox (i : N M) (hi : i < S m) : IU821FO.InCyl (ev i) (look box i) := by
    intro k hk
    have h := fill i hi k hk
    rw [te i hi,(IU622F.cantor_graph (ev i)).fun_eq] at h
    exact h
  obtain ⟨out,hout,hit⟩ := prefixTable_reads hbox ev fbox
  have hw : IU622F.Cell W m j out := by
    simpa only [lo_cp] using hout
  refine ⟨out,hw,fun i hi => ?_⟩
  have hh := hit i hi
  rw [hi_cp,show look q i = poolPrefix (v i) from look_tab prefs hi] at hh
  exact hh

theorem pair_pools_separate {W P f : M.obj}
    (g : IU622F.Generic M (prefixTable M (separatedDenseTable M W)) P)
    (core : ∀ x, M.mem x (Cantor M) → M.mem (IU622F.cantor (view M (read M f x))) P)
    (hf : EmbedsCantor M f) {i j : N M} (ij : i ≠ j) (a b : Real M) :
    physicalPool M f i a ≠ physicalPool M f j b := by
  let v (k : N M) := if k = 0 then i else j
  let c (k : N M) := if k = 0 then a else b
  have vv : Num (base M) (fun r => v (asN M r)) := by
    unfold v
    exact Num.cond ((Num.norm (V.root M)).eq (Num.const _)) (Num.const _) (Num.const _)
  have cc : RV (base M) (fun r => c (asN M r)) := by
    change V (base M) (fun r => (if asN M r = 0 then a else b).v)
    simp only [apply_ite Real.v]
    exact V.ite ((Num.norm (V.root M)).eq (Num.const _)) (V.const _) (V.const _)
  have i0 : v 0 = i := ite_eq_left rfl
  have i1 : v 1 = j := ite_eq_right (sn 0)
  have inj (k l : N M) (hk : k < S 1) (hl : l < S 1)
      (eq : taggedCore M f (v k) (c k) = taggedCore M f (v l) (c l)) : k = l := by
    have two (t : N M) (h : t < S 1) : t = 0 ∨ t = 1 := by
      rcases ltS.mp h with e | e
      · exact .inr e
      · rcases ltS.mp e with e' | n
        · exact .inl e'
        · exact (lt0 _ n).elim
    have ev := (taggedCore_unique hf eq).1
    rcases two k hk with k' | k' <;> rcases two l hl with l' | l'
    · exact k'.trans l'.symm
    · rw [k',l',i0,i1] at ev
      exact (ij ev).elim
    · rw [k',l',i1,i0] at ev
      exact (ij ev.symm).elim
    · exact k'.trans l'.symm
  obtain ⟨B,hB,hit⟩ := generic_pool_rows g core 1 (cp 1 0) v c vv cc inj
  have aa := hit 0 (ltS.mpr (zle _))
  have bb := hit 1 (next _)
  have c0 : c 0 = a := ite_eq_left rfl
  have c1 : c 1 = b := ite_eq_right (sn 0)
  rw [i0,c0] at aa
  rw [i1,c1] at bb
  intro eq
  rw [← eq] at bb
  exact different_cylinders (separatedDenseTable_pair hB) aa bb

structure GenericRawPool (M : Model.{u}) (W P K f : M.obj) : Prop where
  raw : Raw M P K
  graph : ∀ j : N M, read M P j.v = poolMap M f (S j)
  reserved : K = poolMap M f 0
  tests : ∀ (m j : N M) (tags : Fn M) (vals : N M → Real M),
    Num (base M) (fun r => tags (asN M r)) → RV (base M) (fun r => vals (asN M r)) →
    (∀ i k, i < S m → k < S m →
      physicalPool M f (tags i) (vals i) = physicalPool M f (tags k) (vals k) → i = k) →
    ∃ box, IU622F.Cell W m j box ∧ ∀ i, i < S m →
      IU821FO.InCyl (physicalPool M f (tags i) (vals i)) (look box i)

/-- One actual internally coded dense family of disjoint Cantor pools,
one reserved disjoint Cantor pool, and all original finite-arity tests
on their distinct physical points. -/
theorem actual_generic_raw_pool {W : M.obj} (dense : IU622F.Dense (M:=M) W) :
    ∃ P K f, GenericRawPool M W P K f := by
  obtain ⟨C,f,hf,core,g⟩ := actual_all_arity_compact_donor
    (prefixTable_dense (separatedDenseTable_dense dense))
  obtain ⟨P,p,e⟩ := map_exists M.omega (f:=fun i => poolMap M f (S (asN M i)))
    (vPoolMap f (Num.norm (V.root M)).s)
  have Pj (j : N M) : read M P j.v = poolMap M f (S j) := by rw [e _ j.ok,asN_v]
  refine ⟨P,poolMap M f 0,f,⟨⟨p,poolMap_embeds hf 0,?_,?_,?_,?_⟩,Pj,rfl,?_⟩⟩
  · intro i
    rw [Pj]
    exact poolMap_embeds hf _
  · intro i j x y hx hy eq
    obtain ⟨a,rfl⟩ := (real_iff _ _).mp hx
    obtain ⟨b,rfl⟩ := (real_iff _ _).mp hy
    rw [Pj,Pj,poolMap_read,poolMap_read] at eq
    by_cases ij : S i = S j
    · have ee := congrArg pred ij
      rwa [pred_s,pred_s] at ee
    · exact (pair_pools_separate g core hf ij a b (Real.ext eq)).elim
  · intro i x y hx hy eq
    obtain ⟨a,rfl⟩ := (real_iff _ _).mp hx
    obtain ⟨b,rfl⟩ := (real_iff _ _).mp hy
    rw [Pj,poolMap_read,poolMap_read] at eq
    exact pair_pools_separate g core hf (sn i) a b (Real.ext eq)
  · intro x hx n l
    obtain ⟨a,rfl⟩ := (real_iff _ _).mp hx
    obtain ⟨j,hj,h⟩ := pool_near f a n l
    exact ⟨j,hj,fun y hy => by rw [Pj]; exact h y hy⟩
  · intro m j tags vals vv av hin
    have src (i k : N M) (hi : i < S m) (hk : k < S m)
        (e : taggedCore M f (tags i) (vals i) = taggedCore M f (tags k) (vals k)) : i = k := by
      obtain ⟨tag,val⟩ := taggedCore_unique hf e
      exact hin i k hi hk (by rw [tag,val])
    obtain ⟨B,b,h⟩ := generic_pool_rows g core m (cp 0 j) tags vals vv av src
    exact ⟨B,separatedDenseTable_original b,h⟩

end IU311Internal

#print axioms IU311Internal.actual_generic_raw_pool
