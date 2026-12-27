import IU631OmegaProduct
import IU631QuotientDock
import IU632Witness
import IU632Sum

/-! Transport of actual internal fixed unordered ternary maps across a
membership-model bijection. Full subsets and all graph witnesses remain
model sets. -/
open IU16410 IU823FO Classical
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}} {A B f : M.obj}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200

private theorem graph_edge {U V : M.obj → Prop} {F a b : M.obj}
    (h : graph M.mem F U V) (p : app M.mem F a b) : U a ∧ V b := by
  obtain ⟨z,hz,e⟩ := p
  obtain ⟨x,y,hx,hy,w⟩ := h.1 z hz
  have k := op_inj (((op_iff M _ _ _).mp w).symm.trans ((op_iff M _ _ _).mp e))
  exact ⟨k.1 ▸ hx,k.2 ▸ hy⟩

private theorem read_edge {U V : M.obj → Prop} {F a : M.obj}
    (h : graph M.mem F U V) (ha : U a) : app M.mem F a (read M F a) := by
  obtain ⟨b,⟨_,e⟩,_⟩ := h.2 a ha
  exact (read_spec h e).symm ▸ e

private def InvSpec (A f b a : M.obj) := M.mem a A ∧ app M.mem f a b

private def invRead (A f b : M.obj) := pick M.empty (InvSpec A f b)

variable (hf : graph M.mem f (fun a => M.mem a A) (fun b => M.mem b B))
variable (onto : ∀ b, M.mem b B → ∃! a, InvSpec A f b a)

include onto in
private theorem invRead_spec {b : M.obj} (hb : M.mem b B) :
    InvSpec A f b (invRead A f b) := by
  obtain ⟨a,h,u⟩ := onto b hb
  rw [invRead,pick_spec h u]
  exact h

include onto in
private theorem invRead_unique {a b : M.obj} (hb : M.mem b B)
    (h : InvSpec A f b a) : a = invRead A f b := by
  obtain ⟨c,v,u⟩ := onto b hb
  exact (u _ h).trans (pick_spec v u).symm

private theorem invReadV {Γ : Type u} {C : Ctx M Γ} {x : Γ → M.obj} (d : V C x) :
    V C (fun a => invRead A f (x a)) := by
  apply V.pick (r:=fun a => InvSpec A f (x a)) (V.const _)
  unfold InvSpec
  simp only [app_iff]
  fo

private def Pull (A f T S : M.obj) := ∀ a, M.mem a S ↔ M.mem a A ∧ M.mem (read M f a) T
private def pull (A f T : M.obj) := pick M.empty (Pull A f T)

private theorem pull_spec (A f T : M.obj) : Pull A f T (pull A f T) := by
  obtain ⟨S,h⟩ := sep (M:=M) A (p:=fun a => M.mem (read M f a) T) (by fo)
  rw [pull,pick_spec (p:=Pull A f T) h (fun t ht => M.ext _ _ fun a => (ht a).trans (h a).symm)]
  exact h

private theorem pullV {Γ : Type u} {C : Ctx M Γ} {T : Γ → M.obj} (d : V C T) :
    V C (fun a => pull A f (T a)) := by
  apply V.pick (r:=fun a => Pull A f (T a)) (V.const _)
  unfold Pull
  fo

include hf onto in
private theorem pullFull {T : M.obj} (hT : full M.mem T B) :
    full M.mem (pull A f T) A := by
  obtain ⟨subT,g,hg,ug⟩ := hT
  let b0 := fun a => read M f a
  let b1 := fun a => read M g (b0 a)
  let F := fun a => invRead A f (b1 a)
  have b0ok (a) (ha : M.mem a A) : M.mem (b0 a) B :=
    (graph_edge hf (read_edge hf ha)).2
  have b1ok (a) (ha : M.mem a A) : M.mem (b1 a) T :=
    (graph_edge hg (read_edge hg (b0ok a ha))).2
  have e (a) (ha : M.mem a A) : InvSpec A f (b1 a) (F a) :=
    invRead_spec onto (subT _ (b1ok a ha))
  have u (a) (ha : M.mem a A) : M.mem (F a) (pull A f T) := by
    apply (pull_spec A f T _).mpr
    exact ⟨(e a ha).1, (read_spec hf (e a ha).2).symm ▸ b1ok a ha⟩
  have vF : V (base M) F :=
    invReadV ((V.const g).rd ((V.const f).rd (V.root M)))
  obtain ⟨G,hG,dG⟩ := graph_exists_on A (B:=fun a => M.mem a (pull A f T)) vF u
  refine ⟨fun a ha => ((pull_spec A f T a).mp ha).1,G,hG,?_⟩
  intro s hs
  have hsf := (pull_spec A f T s).mp hs
  obtain ⟨b,⟨hb,hsb⟩,uniq⟩ := ug (read M f s) hsf.2
  let a := invRead A f b
  have a' : InvSpec A f b a := invRead_spec onto hb
  have ra : b0 a = b := read_spec hf a'.2
  have rg : b1 a = read M f s := by
    change read M g (b0 a) = read M f s
    rw [ra, read_spec hg hsb]
  have Fa : s = F a := by
    apply invRead_unique onto (subT _ (b1ok a a'.1))
    exact ⟨hsf.1,rg.symm ▸ read_edge hf hsf.1⟩
  refine ⟨a,⟨a'.1,Fa.symm ▸ dG a a'.1⟩,?_⟩
  rintro a₁ ⟨ha₁,es⟩
  have eq : F a₁ = s := (read_spec hG (dG a₁ ha₁)).symm.trans (read_spec hG es)
  have q : app M.mem f s (b1 a₁) := eq ▸ (e a₁ ha₁).2
  have y : b1 a₁ = read M f s := (read_spec hf q).symm
  have x : b0 a₁ = b := uniq _
    ⟨b0ok a₁ ha₁,y ▸ read_edge hg (b0ok a₁ ha₁)⟩
  exact invRead_unique onto hb ⟨ha₁,x ▸ read_edge hf ha₁⟩

include hf onto in
private theorem pullTriple {T : M.obj} (hT : triple M.mem B T) :
    triple M.mem A (pull A f T) := by
  obtain ⟨subT,x,y,z,xy,xz,yz,l⟩ := hT
  have hX : M.mem x T := (l _).mpr (.inl rfl)
  have hY : M.mem y T := (l _).mpr (.inr (.inl rfl))
  have hZ : M.mem z T := (l _).mpr (.inr (.inr rfl))
  let a := invRead A f x
  let b := invRead A f y
  let c := invRead A f z
  have ea : InvSpec A f x a := invRead_spec onto (subT _ hX)
  have eb : InvSpec A f y b := invRead_spec onto (subT _ hY)
  have ec : InvSpec A f z c := invRead_spec onto (subT _ hZ)
  have diff {u v p q : M.obj} (w : app M.mem f p u) (r : app M.mem f q v)
      (ne : u ≠ v) : p ≠ q := by
    rintro rfl
    exact ne ((read_spec hf w).symm.trans (read_spec hf r))
  refine ⟨fun v hv => ((pull_spec A f T v).mp hv).1,a,b,c,
    diff ea.2 eb.2 xy,diff ea.2 ec.2 xz,diff eb.2 ec.2 yz,?_⟩
  intro w
  rw [pull_spec]
  constructor
  · rintro ⟨hw,ht⟩
    rcases (l _).mp ht with e|e|e
    · exact .inl (invRead_unique onto (subT _ hX) ⟨hw,e ▸ read_edge hf hw⟩)
    · exact .inr (.inl (invRead_unique onto (subT _ hY) ⟨hw,e ▸ read_edge hf hw⟩))
    · exact .inr (.inr (invRead_unique onto (subT _ hZ) ⟨hw,e ▸ read_edge hf hw⟩))
  · rintro (rfl|rfl|rfl)
    · exact ⟨ea.1,(read_spec hf ea.2).symm ▸ hX⟩
    · exact ⟨eb.1,(read_spec hf eb.2).symm ▸ hY⟩
    · exact ⟨ec.1,(read_spec hf ec.2).symm ▸ hZ⟩

include hf onto in
private theorem pushTriple {T U : M.obj} (hT : full M.mem T B)
    (hU : triple M.mem (pull A f T) U) :
    ∃ V, triple M.mem T V ∧ pull A f V = U := by
  classical
  obtain ⟨V,hV⟩ := sep (M:=M) B (p:=fun b => ∃ a, M.mem a U ∧ app M.mem f a b) (by
    simp only [app_iff]
    fo)
  have into {a : M.obj} (h : M.mem a U) : M.mem a A ∧ M.mem (read M f a) T :=
    (pull_spec A f T a).mp (hU.1 _ h)
  have eqU : pull A f V = U := by
    apply M.ext
    intro a
    rw [pull_spec]
    constructor
    · rintro ⟨ha,b⟩
      obtain ⟨hab,w,hw,ew⟩ := (hV _).mp b
      obtain ⟨v,_,un⟩ := onto _ hab
      have d : w = a := (un _ ⟨(into hw).1,ew⟩).trans (un _ ⟨ha,read_edge hf ha⟩).symm
      exact d ▸ hw
    · intro ha
      have w := into ha
      have e := read_edge hf w.1
      exact ⟨w.1,(hV _).mpr ⟨(graph_edge hf e).2,a,ha,e⟩⟩
  obtain ⟨_,a,b,c,ab,ac,bc,l⟩ := hU
  have ha := into ((l a).mpr (.inl rfl))
  have hb := into ((l b).mpr (.inr (.inl rfl)))
  have hc := into ((l c).mpr (.inr (.inr rfl)))
  have inj {p q : M.obj} (hp : M.mem p A) (hq : M.mem q A)
      (e : read M f p = read M f q) : p = q := by
    let k := read M f q
    obtain ⟨v,_,un⟩ := onto k (graph_edge hf (read_edge hf hq)).2
    have e' : app M.mem f p (read M f q) := e ▸ read_edge hf hp
    exact (un _ ⟨hp,e'⟩).trans (un _ ⟨hq,read_edge hf hq⟩).symm
  refine ⟨V,⟨?_,read M f a,read M f b,read M f c,
    fun e => ab (inj ha.1 hb.1 e),fun e => ac (inj ha.1 hc.1 e),
    fun e => bc (inj hb.1 hc.1 e),?_⟩,eqU⟩
  · intro t ht
    obtain ⟨_,p,hp,q⟩ := (hV _).mp ht
    exact (read_spec hf q) ▸ (into hp).2
  · intro t
    rw [hV]
    constructor
    · rintro ⟨_,p,hp,w⟩
      have e := (read_spec hf w).symm
      rcases (l _).mp hp with rfl|rfl|rfl
      · exact .inl e
      · exact .inr (.inl e)
      · exact .inr (.inr e)
    · rintro (rfl|rfl|rfl)
      · exact ⟨hT.1 _ ha.2,a,(l _).mpr (.inl rfl),read_edge hf ha.1⟩
      · exact ⟨hT.1 _ hb.2,b,(l _).mpr (.inr (.inl rfl)),read_edge hf hb.1⟩
      · exact ⟨hT.1 _ hc.2,c,(l _).mpr (.inr (.inr rfl)),read_edge hf hc.1⟩

/-- Transport the domain of a single fixed unordered ternary map,
retaining hit on every full internal subset and on the same target. -/
theorem ternary_hits_of_bijection
    (hf : graph M.mem f (fun a => M.mem a A) (fun b => M.mem b B))
    (onto : ∀ b, M.mem b B → ∃! a, M.mem a A ∧ app M.mem f a b)
    {R : M.obj → Prop} (H : hits M.mem A R) :
    hits M.mem B R := by
  obtain ⟨j,hj,hit⟩ := H
  obtain ⟨S,hS⟩ := tripleSet (M:=M) B
  have d : V (base M) (fun t => read M j (pull A f t)) :=
    (V.const j).rd (pullV (V.root M))
  obtain ⟨k,hk,vals⟩ := graph_exists_on S (B:=R) d (by
    intro t ht
    exact (graph_edge hj (read_edge hj (pullTriple hf onto ((hS _).mp ht)))).2)
  refine ⟨k,?_ ,?_⟩
  · rwa [show (fun z => M.mem z S) = triple M.mem B from funext fun z => propext (hS z)] at hk
  · intro T hT r hr
    obtain ⟨u,hu,e⟩ := hit (pull A f T) (pullFull hf onto hT) r hr
    obtain ⟨v,hv,eqv⟩ := pushTriple hf onto hT hu
    refine ⟨v,hv,?_⟩
    have vv : M.mem v S := (hS _).mpr ⟨fun z hz => hT.1 _ (hv.1 _ hz),hv.2⟩
    have h := vals v vv
    rw [eqv,read_spec hj e] at h
    exact h

include hf onto in
/-- The inverse of a genuine internal bijection is an actual internal
graph as well, with its bijectivity proved on the original objects. -/
theorem internal_inverse_graph :
    ∃ g, graph M.mem g (fun b => M.mem b B) (fun a => M.mem a A) ∧
      ∀ a, M.mem a A → ∃! b, M.mem b B ∧ app M.mem g b a := by
  obtain ⟨g,hg,v⟩ := graph_exists_on B (B:=fun a => M.mem a A) (invReadV (V.root M))
    (fun b hb => (invRead_spec onto hb).1)
  refine ⟨g,hg,?_⟩
  intro a ha
  have e := read_edge hf ha
  have hb := (graph_edge hf e).2
  have u := invRead_unique onto hb ⟨ha,e⟩
  have ans := v (read M f a) hb
  rw [←u] at ans
  refine ⟨read M f a,⟨hb,ans⟩,?_⟩
  rintro b ⟨bB,hb⟩
  have s := (read_spec hg hb).symm.trans (read_spec hg (v b bB))
  have q := (invRead_spec onto bB).2
  rw [← s] at q
  exact (read_spec hf q).symm

/-- The original fixed-J product-valued graph has the graph-quotient
input required by Rectangles, on precisely the same model. -/
theorem fixedJForRectangles (M : Model.{u}) (ad : AD M) :
    ∃ G, (IU633FO.model M).quotient M.omega M.empty (1 : N M).v G ∧
      hits M.mem G (product M.mem (quot M) (cantor M)) := by
  obtain ⟨G,f,hg,hf,onto,_⟩ := supportGraphForRectangles M
  exact ⟨G,hg,ternary_hits_of_bijection hf onto (fixedJ M ad).2⟩

/-- The ω case genuinely has an unordered ternary witness on the
literal internal product, with no transitive-model hypothesis. -/
theorem omegaProductUnorderedTernary (M : Model.{u}) (ad : AD M) :
    ∃ P, OmegaProduct M P ∧ hits M.mem P (fun a => M.mem a P) := by
  obtain ⟨P,hP,f,hf,e⟩ := omega_product_equinumerous M
  obtain ⟨g,hg,onto⟩ := internal_inverse_graph hf e
  have h := ternary_hits_of_bijection hg onto (chan_meehan_10_7 ad)
  exact ⟨P,hP,post_hits h ⟨g,hg,fun p hp => (onto _ hp).exists⟩⟩

private def threeOf (M : Model.{u}) (x y z : M.obj) :=
  M.sUnion (M.pair (M.pair x y) (M.pair z z))

private theorem three_mem (x y z t : M.obj) :
    M.mem t (threeOf M x y z) ↔ t = x ∨ t = y ∨ t = z := by
  unfold threeOf
  rw [M.union_spec]
  constructor
  · rintro ⟨p,e,h⟩
    rcases (M.pair_spec _ _ _).mp e with rfl|rfl
    · exact ((M.pair_spec _ _ _).mp h).elim Or.inl (fun a => .inr (.inl a))
    · exact .inr (.inr (((M.pair_spec _ _ _).mp h).elim id id))
  · rintro (rfl|rfl|rfl)
    · exact ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),(M.pair_spec _ _ _).mpr (.inl rfl)⟩
    · exact ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),(M.pair_spec _ _ _).mpr (.inr rfl)⟩
    · exact ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),(M.pair_spec _ _ _).mpr (.inl rfl)⟩

private theorem tupleSet (M : Model.{u}) (n : N M) (S : M.obj) :
    ∃ T, ∀ t, M.mem t T ↔ InjTuple M n S t := by
  obtain ⟨T,h⟩ := sep (M:=M) (M.power (IU633FO.cart M n.v S))
    (p:=InjTuple M n S) (by
      unfold InjTuple graph ExistsUnique
      simp only [op_iff,app_iff]
      fo)
  refine ⟨T,fun t => (h t).trans ⟨And.right,?_⟩⟩
  intro ht
  refine ⟨(M.power_spec _ _).mpr ?_,ht⟩
  intro p hp
  obtain ⟨i,a,hi,ha,e⟩ := ht.1.1 _ hp
  exact (IU633FO.cart_spec _ _ _).mpr ⟨i,a,(op_iff M _ _ _).mp e,hi,ha⟩

private theorem firstIndices {n : N M} (hn : S (S 1) ≤ n) :
    M.mem (0 : N M).v n.v ∧ M.mem (1 : N M).v n.v ∧ M.mem (S (1 : N M)).v n.v :=
  ⟨tll (trans (next (0 : N M)) (trans (next _) (next _))) hn,
    tll (trans (next (1 : N M)) (next _)) hn,tll (next _) hn⟩

private def firstThree (M : Model.{u}) (t : M.obj) :=
  threeOf M (read M t (0 : N M).v) (read M t (1 : N M).v) (read M t (S (1 : N M)).v)

private theorem threeFirst {n : N M} {T t : M.obj} (hn : S (S 1) ≤ n)
    (h : InjTuple M n T t) : triple M.mem T (firstThree M t) := by
  obtain ⟨hi,hj,hk⟩ := firstIndices hn
  have vr (i) (h' : M.mem i n.v) : M.mem (read M t i) T :=
    (graph_edge h.1 (read_edge h.1 h')).2
  refine ⟨?_,_,_,_,?_,?_,?_,three_mem _ _ _⟩
  · intro p hp
    change M.mem p (threeOf M _ _ _) at hp
    rcases (three_mem _ _ _ _).mp hp with rfl|rfl|rfl
    · exact vr _ hi
    · exact vr _ hj
    · exact vr _ hk
  · intro e
    exact nz (N.ext (h.2 _ _ hi hj e)).symm
  · intro e
    exact (sn (1 : N M)) (N.ext (h.2 _ _ hi hk e)).symm
  · intro e
    exact (ne_of_lt (next (1 : N M))) (N.ext (h.2 _ _ hj hk e))

private theorem firstThreeV (M : Model.{u}) :
    V (base M) (fun t => firstThree M t) := by
  unfold firstThree threeOf
  fo

private theorem avoidFrom {g : N M → M.obj} (inj : ∀ i j, g i = g j → i = j) (x : M.obj) :
    ∃ k, ∀ i, k ≤ i → g i ≠ x := by
  by_cases h : ∃ j, g j = x
  · obtain ⟨j,e⟩ := h
    refine ⟨S j,fun i hi v => ?_⟩
    have ee := inj i j (v.trans e.symm)
    exact nlt hi (by simpa only [ee] using next j)
  · exact ⟨0, fun i _ e => h ⟨i,e⟩⟩

private def overrideThree (g : N M → M.obj) (x y z : M.obj) (i : N M) :=
  if i = 0 then x else if i = 1 then y else if i = S 1 then z else g i

private theorem overrideV {g : N M → M.obj} {x y z : M.obj}
    (d : V (base M) (fun a => g (asN M a))) :
    V (base M) (fun a => overrideThree g x y z (asN M a)) := by
  unfold overrideThree
  let i := Num.norm (V.root M)
  exact V.ite (Num.eq i (Num.const 0)) (V.const x)
    (V.ite (Num.eq i (Num.const 1)) (V.const y)
      (V.ite (Num.eq i (Num.const (S 1))) (V.const z) d))

private theorem overrideInj {g : N M → M.obj} {x y z : M.obj}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (ginj : ∀ i j, g i = g j → i = j)
    (away : ∀ i, g i ≠ x ∧ g i ≠ y ∧ g i ≠ z) :
    ∀ i j, overrideThree g x y z i = overrideThree g x y z j → i = j := by
  have choices (i : N M) : i = 0 ∨ i = 1 ∨ i = S 1 ∨ (i ≠ 0 ∧ i ≠ 1 ∧ i ≠ S 1) := by
    by_cases a : i = 0
    · exact .inl a
    by_cases b : i = 1
    · exact .inr (.inl b)
    by_cases c : i = S 1
    · exact .inr (.inr (.inl c))
    · exact .inr (.inr (.inr ⟨a,b,c⟩))
  have a : (1 : N M) ≠ 0 := nz
  have b : S (1 : N M) ≠ 0 := sn _
  have c : S (1 : N M) ≠ 1 := (ne_of_lt (next _)).symm
  intro i j e
  rcases choices i with rfl|rfl|rfl|⟨i0,i1,i2⟩ <;>
    rcases choices j with rfl|rfl|rfl|⟨j0,j1,j2⟩ <;>
    simp [overrideThree, *] at e
  all_goals
    first
    | rfl
    | exact ginj _ _ e
    | exact (xy e.symm).elim
    | exact (xz e.symm).elim
    | exact (yz e.symm).elim
    | exact ((away _).1 e.symm).elim
    | exact ((away _).2.1 e.symm).elim
    | exact ((away _).2.2 e.symm).elim

/-- Extend a genuine triple to every internal arity at least three inside
a full subset. A single internal ω-injection supplies the unused entries. -/
private theorem tupleExtends {R T U : M.obj} {n : N M}
    (hn : S (S 1) ≤ n)
    (count : Embeds M M.omega T) (hS : full M.mem R T)
    (hU : triple M.mem R U) :
    ∃ t, InjTuple M n R t ∧ firstThree M t = U := by
  obtain ⟨g,hg,injg⟩ := count
  obtain ⟨_,f,hf,ontof⟩ := hS
  let F (i : N M) := read M f (read M g i.v)
  have hug (i : N M) : M.mem (read M g i.v) T :=
    (graph_edge hg (read_edge hg i.ok)).2
  have hF (i : N M) : M.mem (F i) R :=
    (graph_edge hf (read_edge hf (hug i))).2
  have FInj (i j : N M) (h : F i = F j) : i = j := by
    obtain ⟨w,_,u⟩ := ontof (F j) (hF j)
    have a := u _ ⟨hug i,h ▸ read_edge hf (hug i)⟩
    have b := u _ ⟨hug j,read_edge hf (hug j)⟩
    exact N.ext (injg _ _ i.ok j.ok (a.trans b.symm))
  obtain ⟨subU,x,y,z,xy,xz,yz,e⟩ := hU
  obtain ⟨i,hi⟩ := avoidFrom FInj x
  obtain ⟨j,hj⟩ := avoidFrom FInj y
  obtain ⟨k,hk⟩ := avoidFrom FInj z
  let d := cp (cp i j) k
  let tail : N M → M.obj := fun r => F (plus d r)
  have far (r : N M) : tail r ≠ x ∧ tail r ≠ y ∧ tail r ≠ z :=
    ⟨hi _ (ll (ll (cpL i j) (cpL _ k)) (leP d r)),
      hj _ (ll (ll (cpR i j) (cpL _ k)) (leP d r)),
      hk _ (ll (cpR _ k) (leP d r))⟩
  have ti : ∀ u v, tail u = tail v → u = v :=
    fun u v h => cancel (FInj _ _ h)
  have dV : V (base M) (fun a => tail (asN M a)) :=
    (V.const f).rd ((V.const g).rd ((Num.const d).add (Num.norm (V.root M))).v)
  let W := overrideThree tail x y z
  have dW := overrideV (x:=x) (y:=y) (z:=z) dV
  have vals (a : M.obj) : M.mem (W (asN M a)) R := by
    unfold W overrideThree
    split
    · exact subU _ ((e x).mpr (.inl rfl))
    split
    · exact subU _ ((e y).mpr (.inr (.inl rfl)))
    split
    · exact subU _ ((e z).mpr (.inr (.inr rfl)))
    · exact hF _
  obtain ⟨t,ht,hv⟩ := graph_exists_on n.v (B:=fun p => M.mem p R) dW (fun a _ => vals a)
  have hread (r : N M) (h : M.mem r.v n.v) : read M t r.v = W r := by
    simpa only [asN_v] using read_spec ht (hv r.v h)
  refine ⟨t,⟨ht,?_⟩,?_⟩
  · intro a b ha hb eq'
    let ia : N M := ⟨a,(IU633FO.below ha)⟩
    let ib : N M := ⟨b,(IU633FO.below hb)⟩
    have r := hread ia ha
    have s := hread ib hb
    exact congrArg N.v (overrideInj xy xz yz ti far ia ib ((r.symm.trans eq').trans s))
  · obtain ⟨a,b,c⟩ := firstIndices hn
    unfold firstThree
    rw [hread 0 a,hread 1 b,hread (S 1) c]
    have a0 : (1 : N M) ≠ 0 := nz
    have b0 : S (1 : N M) ≠ 0 := sn _
    have c0 : S (1 : N M) ≠ 1 := (ne_of_lt (next _)).symm
    simp only [W,overrideThree,ite_true,a0,b0,c0,ite_false]
    exact M.ext _ _ fun r => (three_mem x y z r).trans (e r).symm

/-- The ordered witnesses at all internally finite arities come from
the same fixed readout on the first three entries. Full subsets need
only the internally bijective copy used in their definition. -/
theorem all_ordered_of_ternary {T : M.obj} (count : Embeds M M.omega T)
    (hit : hits M.mem T (fun p => M.mem p T))
    (n : N M) (hn : S (S 1) ≤ n) : ∃ W, Witness M n T W := by
  obtain ⟨j,hj,heavy⟩ := hit
  obtain ⟨U,hU⟩ := tupleSet M n T
  have d : V (base M) (fun u => read M j (firstThree M u)) :=
    (V.const j).rd (firstThreeV M)
  obtain ⟨F,hF,v⟩ := graph_exists_on U (B:=fun p => M.mem p T) d (by
    intro t ht
    exact (graph_edge hj (read_edge hj (threeFirst hn ((hU _).mp ht)))).2)
  have typed : (fun t => M.mem t U) = InjTuple M n T := funext fun t => propext (hU t)
  refine ⟨F,typed ▸ hF,?_⟩
  intro D hD q hq
  obtain ⟨c,hc,e⟩ := heavy D hD q hq
  obtain ⟨t,ht,r⟩ := tupleExtends hn count hD hc
  have ht' : InjTuple M n T t := by
    refine ⟨⟨?_,?_⟩,ht.2⟩
    · intro p hp
      obtain ⟨i,b,hi,hb,w⟩ := ht.1.1 _ hp
      exact ⟨i,b,hi,hD.1 _ hb,w⟩
    · intro i hi
      obtain ⟨b,⟨hb,w⟩,uni⟩ := ht.1.2 i hi
      refine ⟨b,⟨hD.1 _ hb,w⟩,?_⟩
      rintro b' ⟨_,w'⟩
      exact uni _ ⟨(graph_edge ht.1 w').2,w'⟩
  have z := v t ((hU _).mpr ht')
  rw [r,read_spec hj e] at z
  exact ⟨t,ht,z⟩

/-- Fixing one actual quotient class gives an internal countable
reservoir in the literal product, with no choice principle. -/
theorem omegaReservoir {P : M.obj} (hP : OmegaProduct M P) : Embeds M M.omega P := by
  let cls0 := cls (view M M.empty)
  have hc := (mem_quot M cls0).mpr ⟨view M M.empty,rfl⟩
  have r (a) (ha : M.mem a M.omega) : M.mem (M.ordered cls0 a) P :=
    (hP _).mpr ⟨_,_,hc,ha,(op_iff M _ _ _).mpr rfl⟩
  obtain ⟨g,hg,v⟩ := graph_exists_on M.omega (B:=fun a => M.mem a P)
    ((V.const cls0).ord (V.root M)) r
  refine ⟨g,hg,?_⟩
  intro a b ha hb e
  rw [read_spec hg (v a ha),read_spec hg (v b hb)] at e
  exact (op_inj e).2

/-- The exact ordered ω arm of the printed Products theorem, simultaneously
at every arity of the model, and its actual unordered ternary subcase. -/
theorem omegaProductAllOrdered (M : Model.{u}) (ad : AD M) :
    ∃ P, OmegaProduct M P ∧ hits M.mem P (fun a => M.mem a P) ∧
      ∀ n : N M, S (S 1) ≤ n → ∃ W, Witness M n P W := by
  obtain ⟨P,p,h⟩ := omegaProductUnorderedTernary M ad
  exact ⟨P,p,h,all_ordered_of_ternary (omegaReservoir p) h⟩

end InvariantsUniversality.Chapter6.InternalJ
