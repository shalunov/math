import IU845Baire
namespace IU845
universe u
variable {M : Type u} [L.Structure M] {w X x a b k i j m : M}

theorem ZF.playSpace (Z : ZF M) (w : M) : ∃ X, ∀ x, x ∈ₘ X ↔ Plays w x := by
  obtain ⟨T,ht,he⟩ := Z.relation w w (fun i _ => i = i) (dEq (atomVar 0) (atomVar 0))
  obtain ⟨P,hp⟩ := Z.power T
  have d : D (fun v : Fin 1 → M => Plays w (v 0)) := by
    unfold Plays MapOn Graph
    change D (fun v : Fin 1 → M =>
      (∀ p, p ∈ₘ v 0 → ∃ a b, a ∈ₘ w ∧ b ∈ₘ w ∧ OP a b p) ∧
      (∀ a, a ∈ₘ w → ∃ b, At (v 0) a b ∧ ∀ c, At (v 0) a c → c = b))
    by_formula
  obtain ⟨X,hx⟩ := Z.sep P (Plays w) d
  refine ⟨X,fun x => (hx x).trans ⟨And.right,?_⟩⟩
  intro play
  refine ⟨(hp x).mpr ?_,play⟩
  intro p h
  obtain ⟨a,b,aw,bw,op⟩ := play.1 p h
  obtain ⟨q,qt,oq⟩ := (he a b aw bw).mpr rfl
  exact Z.uniqueOP oq op ▸ qt

theorem ZF.constPlay (Z : ZF M) (h : a ∈ₘ w) : ∃ x, Plays w x := by
  obtain ⟨x,hx,_⟩ := Z.formGraph w (fun _ v => v = a) (fun v => v ∈ₘ w)
    (dEq (atomVar 1) (atomParam a)) (fun _ _ => ⟨a,rfl,fun _ e => e⟩)
    (fun _ _ _ e => e.symm ▸ h)
  exact ⟨x,hx⟩

theorem ZF.playEq (Z : ZF M) (ha : Plays w a) (hb : Plays w b)
    (e : ∀ i, i ∈ₘ w → SameMove i a b) : a = b := by
  apply Z.ext
  intro p
  constructor
  · intro hp
    obtain ⟨i,m,iw,_,op⟩ := ha.1 p hp
    obtain ⟨q,hq,oq⟩ := (e i iw m).mp ⟨p,hp,op⟩
    exact Z.uniqueOP oq op ▸ hq
  · intro hp
    obtain ⟨i,m,iw,_,op⟩ := hb.1 p hp
    obtain ⟨q,hq,oq⟩ := (e i iw m).mpr ⟨p,hp,op⟩
    exact Z.uniqueOP oq op ▸ hq

def Update (x i m y : M) := ∀ j v, At y j v ↔
  (j = i ∧ v = m) ∨ (¬ j = i ∧ At x j v)

theorem ZF.update (Z : ZF M) (hx : Plays w x) (iw : i ∈ₘ w) (mw : m ∈ₘ w) :
    ∃ y, Plays w y ∧ Update x i m y := by
  let P (j v : M) := (j = i ∧ v = m) ∨ (¬ j = i ∧ At x j v)
  have d : D (fun v : Fin 2 → M => P (v 0) (v 1)) := by
    unfold P
    by_formula
  have tot : ∀ j, j ∈ₘ w → ∃! v, P j v := by
    intro j jw
    by_cases e : j = i
    · exact ⟨m,.inl ⟨e,rfl⟩,fun _ h => (h.resolve_right (fun r => r.1 e)).2⟩
    · obtain ⟨n,jn⟩ := Graph.get hx jw
      exact ⟨n,.inr ⟨e,jn⟩,fun _ h =>
        Graph.uniq hx (h.resolve_left (fun r => e r.1)).2 jn⟩
  have ran : ∀ j, j ∈ₘ w → ∀ v, P j v → v ∈ₘ w :=
    fun _ _ _ h => h.elim (fun e => e.2.symm ▸ mw) (fun e => (Graph.pair hx e.2).2)
  obtain ⟨y,hy,e⟩ := Z.formGraph w P (fun v => v ∈ₘ w) d tot ran
  refine ⟨y,hy,?_⟩
  intro j v
  by_cases jw : j ∈ₘ w
  · exact e j jw v
  · exact iff_of_false (fun h => jw (hy.pair h).1) (fun h => h.elim
      (fun t => jw (t.1.symm ▸ iw)) (fun t => jw (Graph.pair hx t.2).1))

theorem ZF.prev (Z : ZF M) (hw : Omega w) :
    ∀ k, k ∈ₘ w → EmptySet k ∨ ∃ i, i ∈ₘ w ∧ Succ i k := by
  apply Z.omegaInd hw (fun k => EmptySet k ∨ ∃ i, i ∈ₘ w ∧ Succ i k)
  · unfold EmptySet Succ
    by_formula
  · exact fun _ h => .inl h
  · exact fun i iw _ _ s => .inr ⟨i,iw,s⟩

theorem ZF.succEq (Z : ZF M) (h : Succ k i) (s : Succ k j) : i = j :=
  Z.ext _ _ fun x => (h x).trans (s x).symm

theorem ZF.succMem (Z : ZF M) (hw : Omega w) (h : Succ i j)
    (iw : i ∈ₘ w) : j ∈ₘ w := by
  obtain ⟨l,s,lw⟩ := hw.1.2 i iw
  exact Z.succEq s h ▸ lw

set_option maxHeartbeats 1500000 in
/-- Solve a strictly causal response equation internally, by updating
one coordinate at each stage and taking the coherent diagonal. -/
theorem ZF.causal (Z : ZF M) (hw : Omega w) (R : M → M → M → Prop)
    (dr : D (fun v : Fin 3 → M => R (v 0) (v 1) (v 2)))
    (tot : ∀ i, i ∈ₘ w → ∀ x, Plays w x → ∃! v, v ∈ₘ w ∧ R i x v)
    (causal : ∀ i x y m, i ∈ₘ w → Plays w x → Plays w y →
      Agree i x y → R i x m → R i y m) :
    ∃ x, Plays w x ∧ ∀ i m, At x i m → R i x m := by
  obtain ⟨z,hz,zw⟩ := hw.1.1
  obtain ⟨X,ex⟩ := Z.playSpace w
  obtain ⟨a,pa⟩ := Z.constPlay zw
  let S (i x y : M) := ∃ m, R i x m ∧ m ∈ₘ w ∧ Update x i m y
  have ds : D (fun v : Fin 3 → M => S (v 0) (v 1) (v 2)) := by
    unfold S Update
    apply dEx
    apply dAnd
    · exact Set.Definable.preimage_comp
        (![Sum.inl 0, Sum.inl 1, Sum.inr 0] : Fin 3 → Fin 3 ⊕ Fin 1) dr
    · by_formula
  have us : ∀ i, i ∈ₘ w → ∀ x, x ∈ₘ X → ∃! y, y ∈ₘ X ∧ S i x y := by
    intro i iw x xx
    have px := (ex x).mp xx
    obtain ⟨m,⟨mw,r⟩,u⟩ := tot i iw x px
    obtain ⟨y,py,h⟩ := Z.update px iw mw
    refine ⟨y,⟨(ex y).mpr py,m,r,mw,h⟩,?_⟩
    rintro b ⟨bx,n,r',nw,h'⟩
    rw [u n ⟨nw,r'⟩] at h'
    exact Z.playEq ((ex b).mp bx) py (fun j _ v => (h' j v).trans (h j v).symm)
  obtain ⟨f,g,_,step⟩ := Z.run hw hz zw ((ex a).mpr pa) S ds us
  have play {i b : M} (h : At f i b) := (ex b).mp (Graph.pair g h).2
  let T (i m : M) := ∃ j b, Succ i j ∧ At f j b ∧ At b i m
  have dt : D (fun v : Fin 2 → M => T (v 0) (v 1)) := by
    unfold T Succ
    by_formula
  have ut : ∀ i, i ∈ₘ w → ∃! m, T i m := by
    intro i iw
    obtain ⟨j,s,jw⟩ := hw.1.2 i iw
    obtain ⟨b,fb⟩ := Graph.get g jw
    obtain ⟨m,bm⟩ := Graph.get (play fb) iw
    refine ⟨m,⟨j,b,s,fb,bm⟩,?_⟩
    rintro n ⟨l,c,t,fc,cn⟩
    rw [Z.succEq t s] at fc
    rw [Graph.uniq g fc fb] at cn
    exact Graph.uniq (play fb) cn bm
  have rt : ∀ i, i ∈ₘ w → ∀ m, T i m → m ∈ₘ w := by
    rintro i _ m ⟨_,_,_,fb,bm⟩
    exact (Graph.pair (play fb) bm).2
  obtain ⟨x,px,e⟩ := Z.formGraph w T (fun m => m ∈ₘ w) dt ut rt
  have ag : ∀ i, i ∈ₘ w → ∀ b, At f i b → Agree i b x := by
    apply Z.omegaInd hw (fun i => ∀ b, At f i b → Agree i b x)
    · unfold Agree
      by_formula
    · exact fun _ empty _ _ j hj => (empty j hj).elim
    · intro i iw ih j s b fb k kj v
      obtain ⟨c,fc⟩ := Graph.get g iw
      obtain ⟨m,_,_,h⟩ := step i j c b s fc fb
      rcases (s k).mp kj with ki|rfl
      · have ne : k ≠ i := fun eq => Z.noCycle ki (by subst k; exact ki)
        rw [h k v,ih c fc k ki v]
        simp only [ne,false_and,false_or,not_false_eq_true,true_and]
      · refine ⟨fun bv => (e _ iw v).mpr ⟨j,b,s,fb,bv⟩,?_⟩
        intro xv
        obtain ⟨n,bn⟩ := Graph.get (play fb) iw
        exact px.uniq ((e _ iw n).mpr ⟨j,b,s,fb,bn⟩) xv ▸ bn
  refine ⟨x,px,?_⟩
  intro i m xm
  have iw := (px.pair xm).1
  obtain ⟨b,fb⟩ := Graph.get g iw
  obtain ⟨j,c,s,fc,cm⟩ := (e i iw m).mp xm
  obtain ⟨n,r,_,h⟩ := step i j b c s fb fc
  have eq := Graph.uniq (play fc) ((h i n).mpr (.inl ⟨rfl,rfl⟩)) cm
  exact causal i b x m iw (play fb) px (ag i iw b fb) (eq ▸ r)
end IU845
