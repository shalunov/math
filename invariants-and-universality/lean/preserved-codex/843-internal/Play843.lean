import Model843
import IU823Runs
open IU823FO IU16410 Classical
noncomputable section
namespace IU843FO
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4200
open IU842 (fn seq play stage legal lag)

theorem onto842 {Y q : M.obj} (hc : IU842.ontoCount M.omega Y q) :
    CountableOnto M Y q := by
  intro y hy
  obtain ⟨⟨x,hx⟩,g,hg,hi⟩ := hc y hy
  refine ⟨⟨x,(edge842 _ _ _).mp hx⟩,g,?_,?_,?_⟩
  · intro p hp
    obtain ⟨t,k,ht,hk,o⟩ := hg.1 p hp
    exact ⟨t,(edge842 _ _ _).mp ht,⟨k,hk⟩,(op842 _ _ _).mp o⟩
  · intro t ht
    obtain ⟨i,gi⟩ := hg.val ((edge842 _ _ _).mpr ht)
    exact ⟨⟨i,(hg.typed gi).2⟩,(edge842 _ _ _).mp gi,fun j hj =>
      N.ext (hg.unique ((edge842 _ _ _).mpr hj) gi (hg.typed gi).1)⟩
  · exact fun _ _ _ h k => hi _ _ _ ((edge842 _ _ _).mpr h) ((edge842 _ _ _).mpr k)

theorem seq_val {a n : M.obj} (h : seq M.omega n a) {i : N M} (hi : M.mem i.v n) :
    IU842.G a i.v (val M a i).v := by
  obtain ⟨v,hv⟩ := h.val hi
  have eq : read M a i.v = v := pick_spec (p:=M.atPair a i.v)
    ((edge842 _ _ _).mp hv) (fun j hj => h.unique ((edge842 _ _ _).mpr hj) hv hi)
  let k : N M := ⟨v,(h.typed hv).2⟩
  rw [val,eq,show asN M v = k from asN_v k]
  exact hv

theorem play_graph {x : M.obj} (h : play M.omega x) : Graph (val M x) x := by
  intro p
  constructor
  · intro hp
    obtain ⟨a,b,ha,_,o⟩ := h.1 p hp
    let i : N M := ⟨a,ha⟩
    have hv := h.unique (x:=a) (a:=b) ⟨p,hp,o⟩ (seq_val h (i:=i) ha) ha
    exact ⟨i,by rw [(op842 _ _ _).mp o,hv]⟩
  · rintro ⟨i,rfl⟩
    exact (edge842 _ _ _).mp (seq_val h i.ok)

theorem prefix_val {x a n : M.obj} (px : play M.omega x)
    (sa : seq M.omega n a) (ax : M.sub a x)
    {i : N M} (hi : M.mem i.v n) : val M a i = val M x i :=
  N.ext (px.unique ((seq_val sa hi).liftSub ax) (seq_val px i.ok) i.ok)

theorem pair_payoff {x y W : M.obj} (px : play M.omega x) (py : play M.omega y) :
    (∃ z, pairPlay (val M x) (val M y) z ∧ M.mem z W) ↔ IU842.G W x y := by
  rw [edge842]
  constructor
  · rintro ⟨z,⟨s,t,hs,ht,rfl⟩,hz⟩
    rwa [hs.eq (play_graph px),ht.eq (play_graph py)] at hz
  · exact fun e => ⟨_,⟨_,_,play_graph px,play_graph py,rfl⟩,e⟩

def Length (M : Model.{u}) (a : M.obj) (i : N M) :=
  ∀ k : N M, k < i ↔ ∃ v, M.atPair a k.v v

theorem length_seq {a : M.obj} {i : N M} (h : seq M.omega i.v a) : Length M a i :=
  fun _ => ⟨fun h' => ⟨_,(edge842 _ _ _).mp (seq_val h h')⟩,
    fun ⟨_,hv⟩ => (h.typed ((edge842 _ _ _).mpr hv)).1⟩

theorem len_unique {a : M.obj} {i j : N M} (hi : Length M a i) (hj : Length M a j) :
    i = j :=
  anti ((total _ _).resolve_right fun h => ir _ ((hj _).mpr ((hi _).mp h)))
    ((total _ _).resolve_right fun h => ir _ ((hi _).mpr ((hj _).mp h)))

def move (s : Fn M) (turn : Prop) (i : N M) (a b : M.obj) :=
  if turn then s (cp i (history (val M a) (val M b) i))
  else s (cp (cp i (history (val M b) (val M a) i)) (val M b i))

def Reply (s : Fn M) (turn : Prop) (p v : M.obj) :=
  ∃ a b, p = M.ordered a b ∧ ∃ i : N M, Length M a i ∧ v = (move s turn i a b).v

theorem strategy_graph (s : Fn M) (hs : Inside s) (turn : Prop) (l : M.obj) :
    ∃ t, fn t (stage M.empty M.omega l) (IU842.N M.omega) ∧
      ∀ p v, IU842.G t p v → Reply s turn p v := by
  obtain ⟨X,hX⟩ := (sameZF M).stageSet l
  have d : D (base M).up.up (fun a => Reply s turn a.1.2 a.2) := by
    rw [← hs.graph.fun_eq]
    unfold Reply Length Sets.atPair move
    by_cases h : turn
    · simp only [ite_eq_left h]
      fpure
    · simp only [ite_eq_right h]
      fpure
  obtain ⟨t,ht⟩ := relation_exists X M.omega (Reply s turn) d
  have out (p v) (h : IU842.G t p v) := (ht.edge.mp ((edge842 _ _ _).mp h)).2.2
  refine ⟨t,⟨?_,?_⟩,out⟩
  · intro z hz
    obtain ⟨x,y,hx,hy,eq,_⟩ := (ht z).mp hz
    exact ⟨x,y,(hX x).mp hx,hy,(op842 _ _ _).mpr eq⟩
  intro p hp
  have st := hp
  obtain ⟨i,j,a,b,hi,_,ha,_,o⟩ := hp
  let n : N M := ⟨i,hi⟩
  have hn := length_seq (i:=n) ha
  have op := (op842 _ _ _).mp o
  refine ⟨(move s turn n a b).v,(edge842 _ _ _).mpr
    (ht.edge.mpr ⟨(hX p).mpr st,N.ok _,a,b,op,n,hn,rfl⟩),?_⟩
  intro v hv
  obtain ⟨c,d,e,m,hd,rfl⟩ := out _ _ hv
  obtain ⟨rfl,rfl⟩ := op_inj (M:=M) (e.symm.trans op)
  rw [len_unique hd hn]

theorem move_of_legal {s : Fn M} {turn : Prop} {l t x y : M.obj}
    (out : ∀ p v, IU842.G t p v → Reply s turn p v)
    (hx : play M.omega x) (hy : play M.omega y) (law : legal M.empty M.omega l t x y M.omega)
    (side : turn ↔ l = M.empty) (i : N M) : val M x i = move s turn i x y := by
  obtain ⟨j,a,b,p,v,lg,ha,ax,hb,by',o,tv,xv⟩ := law i.v i.ok
  obtain ⟨a',b',op,k,hk,rfl⟩ := out _ _ tv
  obtain ⟨rfl,rfl⟩ := op_inj (M:=M) (op.symm.trans ((op842 _ _ _).mp o))
  have he := len_unique hk (length_seq (i:=i) ha)
  subst k
  have ei := N.ext (hx.unique (seq_val hx i.ok) xv i.ok)
  rw [ei]
  unfold move
  by_cases e : turn
  · have eq := (lg.resolve_right (fun h => h.1 (side.mp e))).2
    subst j
    have hh := (history_exact (fnVal M a') (fnVal M b') (fnVal M x) (fnVal M y) i).mpr
      (fun _ h => ⟨prefix_val hx ha ax h,prefix_val hy hb by' h⟩)
    simp only [ite_eq_left e,hh]
  · have ss := (lg.resolve_left (fun h => e (side.mpr h.1))).2
    have hi : M.mem i.v j := (ss i.v).mpr (.inr rfl)
    have hh := (history_exact (fnVal M b') (fnVal M a') (fnVal M y) (fnVal M x) i).mpr
      (fun k h => ⟨prefix_val hy hb by' ((ss k.v).mpr (.inl h)),prefix_val hx ha ax h⟩)
    simp only [ite_eq_right e,hh,prefix_val hy hb by' (i:=i) hi]

theorem sameAD (had : IU823FO.AD M) : IU842.AD M.omega := by
  apply (sameZF M).AD_iff_fullAD.mpr
  intro W hw
  have h : ∀ z, M.mem z W → ∃ p q, pairPlay (M:=M) p q z := by
    intro z hz
    obtain ⟨x,y,hx,hy,eq⟩ := hw z hz
    exact ⟨_,_,x,y,play_graph hx,play_graph hy,(op842 _ _ _).mp eq⟩
  rcases had W h with ⟨s,hs,f⟩ | ⟨s,hs,f⟩
  · obtain ⟨t,ht,out⟩ := strategy_graph s hs True M.empty
    left
    refine ⟨t,ht,?_⟩
    intro x y px py law
    apply (pair_payoff px py).mp
    exact (f _ _ (fnVal M x) (fnVal M y) (fun i => by
      simpa only [move,ite_true] using
        move_of_legal out px py law (iff_of_true trivial rfl) i)).mpr trivial
  · obtain ⟨t,ht,out⟩ := strategy_graph s hs False M.omega
    right
    refine ⟨t,ht,?_⟩
    intro x y px py law a
    apply (f _ _ (fnVal M x) (fnVal M y) ?_).mp ((pair_payoff px py).mpr a)
    intro i
    simpa only [move,ite_false] using
      move_of_legal out py px law (iff_of_false id (sameZF M).wne) i
end IU843FO
