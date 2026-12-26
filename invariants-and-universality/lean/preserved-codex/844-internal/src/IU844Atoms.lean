import IU844Counting
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c b n m i j W U H X Y E coin A f g s t r x y : M}
set_option maxHeartbeats 22000000
set_option maxRecDepth 5000

theorem Fair.wordEquip (hf : Fair w c coin) (zf : ZF M) (hw : Omega w)
    (hn : n ∈ᵐ w) (tb : Two b) (fs : FuncSpace n b W) :
    ∃ d, d ∈ᵐ w ∧ NExpTwo n d ∧ Equip d W := by
  obtain ⟨z,o,ez,so,sb⟩ := tb
  obtain ⟨r,hr⟩ := hf.point zf hw
  obtain ⟨_,_,_,_,d,dw,pow,_⟩ := hf.2 n r hn hr
  refine ⟨d,dw,pow,?_⟩
  obtain ⟨P,hp,e,he,ie⟩ := pow
  have tot : ∀ X, X ∈ᵐ P → ∃! u, Marked n b z o X u :=
    fun X _ => zf.marked n X so sb
  obtain ⟨g,gg,rg⟩ := zf.graphOf _ P (FO.marked n b z o) tot
  have mg : Maps g P W :=
    ⟨gg,fun X s _ app => (fs s).2 ((rg X s).1 app).2.1⟩
  obtain ⟨f,mf,comp⟩ := he.1.compose mg zf
  have read : ∀ i s, App f i s → ∃ X, App e i X ∧ X ∈ᵐ P ∧ Marked n b z o X s := by
    intro i s app
    obtain ⟨X,hX⟩ := he.1.1.total (mf.1.domain app)
    obtain ⟨t,ht⟩ := gg.total (he.1.2 _ _ (he.1.1.domain hX) hX)
    obtain rfl := mf.1.unique app (comp _ _ _ hX ht)
    exact ⟨X,hX,(rg X s).1 ht⟩
  refine ⟨f,⟨mf,?_⟩,?_⟩
  · intro s sw
    obtain ⟨X,hx,h⟩ := ((fs s).1 sw).bits zf ez so sb
    obtain ⟨j,hj,hj'⟩ := he.2 X ((hp X).2 hx)
    exact ⟨j,hj,comp j X s hj' ((rg X s).2 ⟨(hp X).2 hx,h⟩)⟩
  · intro i j k ik jk
    obtain ⟨X,ix,hx,mx⟩ := read _ _ ik
    obtain ⟨Y,jy,hy,my⟩ := read _ _ jk
    have xy := zf.ext X Y fun a => by
      by_cases ha : a ∈ᵐ n
      · exact (mx.2 a ha).1.trans (my.2 a ha).1.symm
      · exact iff_of_false (fun h => ha ((hp X).1 hx _ h)) (fun h => ha ((hp Y).1 hy _ h))
    exact ie _ _ X ix (xy.symm ▸ jy)

theorem ZF.extendTape (zf : ZF M) (hw : Omega w) (hn : n ∈ᵐ w)
    (cb : FuncSpace w b c) (tb : Two b) (ms : Maps s n b) :
    ∃ r, r ∈ᵐ c ∧ PrefixEq s r n := by
  obtain ⟨z,o,_,so,sb⟩ := tb
  let R := fun i a => App s i a ∨ (¬ i ∈ᵐ n ∧ a = z)
  have d : Internal₂ R := by
    intro α x y hx hy
    unfold R
    inside
  have t : ∀ i, i ∈ᵐ w → ∃! a, R i a := by
    intro i _
    by_cases h : i ∈ᵐ n
    · obtain ⟨a,ha,un⟩ := ms.1.2 i h
      exact ⟨a,.inl ha,fun v e => e.elim (un v) (fun u => absurd h u.1)⟩
    · exact ⟨z,.inr ⟨h,rfl⟩,fun _ e => e.elim (fun a => absurd (ms.1.domain a) h) And.right⟩
  obtain ⟨r,gr,rep⟩ := zf.graphOf _ w d t
  refine ⟨r,(cb r).2 ⟨gr,?_⟩,?_⟩
  · intro i a _ app
    rcases ((rep i a).1 app).2 with g|⟨_,rfl⟩
    · exact ms.2 _ _ (ms.1.domain g) g
    · exact sb.sub _ so.mem
  · intro i hi k
    exact ⟨fun app => (rep i k).2 ⟨zf.natSub hw hn _ hi,.inl app⟩,
      fun app => ((rep i k).1 app).2.resolve_right (fun p => p.1 hi)⟩

def AtomUnion (c n f i A : M) : Prop :=
  ∀ r, r ∈ᵐ A ↔ r ∈ᵐ c ∧ ∃ j s, j ∈ᵐ i ∧ App f j s ∧ PrefixEq s r n

theorem FO.atomUnion (c n f : M) : Internal₂ (AtomUnion c n f) := by
  intro α i a hi ha
  unfold AtomUnion
  repeat' first | apply FO.pref | in_step

theorem ZF.atoms (zf : ZF M) (c n f i : M) : ∃ A, AtomUnion c n f i A := by
  apply zf.sep (fun r => ∃ j s, j ∈ᵐ i ∧ App f j s ∧ PrefixEq s r n) c
  repeat' first | apply FO.pref | in_step

theorem AtomUnion.openSet (h : AtomUnion c n f i A) (hn : n ∈ᵐ w) :
    OpenSet w c A := by
  refine ⟨fun r hr => ((h r).1 hr).1,?_⟩
  intro r hr
  obtain ⟨_,k,s,hk,app,ep⟩ := (h r).1 hr
  exact ⟨n,hn,fun t ht e => (h t).2 ⟨ht,k,s,hk,app,ep.trans e⟩⟩

theorem AtomUnion.empty (h : AtomUnion c n f i A) (ei : EmptySet i) : EmptySet A := by
  intro r hr
  obtain ⟨_,k,_,hk,_⟩ := (h r).1 hr
  exact ei k hk

theorem AtomUnion.add (h : AtomUnion c n f i X) (h' : AtomUnion c n f j Y)
    (zf : ZF M) (hw : Omega w) (hf : Fair w c coin) (cb : FuncSpace w b c) (tb : Two b)
    (hn : n ∈ᵐ w) (fs : FuncSpace n b W) (mf : Maps f m W) (inj : InjectiveGraph f)
    (si : Succ i j) (im : i ∈ᵐ m) (cx : App coin X x) (cy : App coin Y y) :
    ∃ d, Dyadic w n d ∧ RSum w x d y := by
  obtain ⟨s,is'⟩ := mf.1.total im
  have ms := (fs s).1 (mf.2 i s im is')
  obtain ⟨r,rc,ep⟩ := zf.extendTape hw hn cb tb ms
  obtain ⟨B,d,hB,app,dy⟩ := hf.2 n r hn rc
  have dis : Disj X B := by
    intro t tx bt
    obtain ⟨_,k,u,ki,ku,ut⟩ := (h t).1 tx
    have mu := (fs u).1 (mf.2 k u (mf.1.domain ku) ku)
    have eq := zf.graph_ext mu.1 ms.1 (ut.trans ((ep.trans ((hB t).1 bt).2).symm))
    obtain rfl := inj k i s (eq ▸ ku) is'
    exact zf.not_mem_self _ ki
  have un : Union X B Y := by
    intro t
    constructor
    · intro ty
      obtain ⟨tc,k,u,kj,ku,e⟩ := (h' t).1 ty
      rcases (si k).1 kj with ki|rfl
      · exact .inl ((h t).2 ⟨tc,k,u,ki,ku,e⟩)
      · obtain rfl := mf.1.unique ku is'
        exact .inr ((hB t).2 ⟨tc,ep.symm.trans e⟩)
    · rintro (tx|bt)
      · obtain ⟨tc,k,u,ki,ku,e⟩ := (h t).1 tx
        exact (h' t).2 ⟨tc,k,u,si.sub k ki,ku,e⟩
      · obtain ⟨tc,e⟩ := (hB t).1 bt
        exact (h' t).2 ⟨tc,i,s,si.mem,is',ep.trans e⟩
  obtain ⟨_,_,law⟩ := hf.1.1
  exact ⟨d,dy,law.2.2.2.2.1 X B Y x d y (law.2.1.domain cx)
    (law.2.1.domain app) dis un cx app cy⟩

end IU844
