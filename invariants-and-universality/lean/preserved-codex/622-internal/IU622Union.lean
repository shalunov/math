import IU622Split
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 1250000
open IU16410
universe u
namespace IU622
variable {M : Sets.{u}} {A : Type u}

theorem ordinal_gap (Z : ZF M) {a b : M.obj} (ha : M.Ordinal a) (hb : M.Ordinal b)
    (n : ¬ M.sub a b) : ∃ x, M.mem x a ∧ ∀ t, M.mem t x ↔ M.mem t a ∧ M.mem t b := by
  let s : Nat → M.obj := fun _ => b
  have d : D (M:=M) ⟨fun x => push x s⟩ (fun x => ¬M.mem x b) :=
    (V.mem ⟨0,fun _ => rfl⟩ ⟨1,fun _ => rfl⟩).neg
  have ne : ∃ x, M.mem x a ∧ ¬M.mem x b := by
    apply Classical.byContradiction
    exact fun h => n fun t ht => Classical.byContradiction fun k => h ⟨t,ht,k⟩
  obtain ⟨x,hx,nx,minx⟩ := least Z s a _ d ne
  refine ⟨x,hx,?_⟩
  intro t
  constructor
  · intro ht
    have e := ha.1 _ hx _ ht
    exact ⟨e,Classical.byContradiction fun g => minx t e g ht⟩
  · rintro ⟨t₁,t₂⟩
    rcases ha.2.2 _ _ t₁ hx with rfl|k|k
    · exact (nx t₂).elim
    · exact k
    · exact (nx (hb.1 _ t₂ _ k)).elim

theorem ordinal_compare (Z : ZF M) {a b : M.obj} (ha : M.Ordinal a) (hb : M.Ordinal b) :
    a = b ∨ M.mem a b ∨ M.mem b a := by
  by_cases ab : M.sub a b
  · by_cases ba : M.sub b a
    · exact .inl (Z.ext _ _ fun t => ⟨ab t,ba t⟩)
    · obtain ⟨x,hx,e⟩ := ordinal_gap Z hb ha ba
      have q := Z.ext x a fun t => (e t).trans ⟨And.right,fun h => ⟨ab _ h,h⟩⟩
      exact .inr (.inl (q ▸ hx))
  · obtain ⟨x,hx,e⟩ := ordinal_gap Z ha hb ab
    by_cases ba : M.sub b a
    · have q := Z.ext x b fun t => (e t).trans ⟨And.right,fun h => ⟨ba _ h,h⟩⟩
      exact .inr (.inr (q ▸ hx))
    · obtain ⟨y,hy,r⟩ := ordinal_gap Z hb ha ba
      have q := Z.ext x y fun t => (e t).trans (and_comm.trans (r t).symm)
      exact (not_mem_self Z _ ((e x).mpr ⟨hx,q.symm ▸ hy⟩)).elim

theorem omega_ordinal (Z : ZF M) : M.Ordinal M.omega :=
  ⟨nat_sub Z,fun x h => (nat_ord Z x h).1,
    fun x y h k => ordinal_compare Z (nat_ord Z x h) (nat_ord Z y k)⟩

theorem ordinal_order (Z : ZF M) {a : M.obj} (ha : M.Ordinal a) :
    ∃ W, WellOrders M W a ∧ ∀ i j, M.atPair W i j ↔ M.mem i a ∧ M.mem j a ∧ M.mem i j := by
  let s : Nat → M.obj := fun _ => a
  let e : Env M (M.obj × M.obj × M.obj) := ⟨fun v => push v.2.2 (push v.2.1 (push v.1 s))⟩
  have X : V e (fun v => v.2.1) := ⟨1,fun _ => rfl⟩
  have Y : V e (fun v => v.2.2) := ⟨0,fun _ => rfl⟩
  have B : V e (fun _ => a) := ⟨3,fun _ => rfl⟩
  obtain ⟨W,r,h⟩ := table Z a a s (fun i j => M.mem i a ∧ M.mem j a ∧ M.mem i j)
    ((X.mem B).and ((Y.mem B).and (X.mem Y))) (fun _ _ k => ⟨k.1,k.2.1⟩)
  refine ⟨W,⟨?_,?_,?_,?_,?_⟩,r⟩
  · intro p hp
    obtain ⟨i,j,eq,hi,hj,_⟩ := h _ hp
    exact ⟨i,j,hi,hj,eq⟩
  · exact fun f _ p => not_mem_self Z _ ((r f f).mp p).2.2
  · intro i j hi hj
    rcases ha.2.2 _ _ hi hj with q|q|q
    · exact .inl q
    · exact .inr (.inl ((r _ _).mpr ⟨hi,hj,q⟩))
    · exact .inr (.inr ((r _ _).mpr ⟨hj,hi,q⟩))
  · intro i j k ij jk
    obtain ⟨hi,_,p⟩ := (r _ _).mp ij
    obtain ⟨_,hk,q⟩ := (r _ _).mp jk
    exact (r _ _).mpr ⟨hi,hk,ha.2.1 _ hk _ q _ p⟩
  · rintro T _ ⟨x,hx⟩
    obtain ⟨i,hi,w⟩ := Z.foundation T (fun q => Z.empty x (q ▸ hx))
    exact ⟨i,hi,fun j hj p => w j ((r _ _).mp p).2.2 hj⟩

def Slice (M : Sets) (G p t S : M.obj) : Prop :=
  ∀ q, M.mem q S ↔ M.atPair G (M.ordered p t) q

theorem V.slice {e : Env M A} {G p t S : A → M.obj}
    (Z : ZF M) (hg : V e G) (hp : V e p) (ht : V e t) (hs : V e S) :
    D e (fun v => Slice M (G v) (p v) (t v) (S v)) := by
  have d : D e (fun v => ∃ z, z = M.ordered (p v) (t v) ∧
      ∀ q, M.mem q (S v) ↔ M.atPair (G v) z q) := by
    apply D.ex
    apply D.and (V.ordered Z hp.up ht.up (last e))
    apply D.all
    exact ((last e.up).mem hs.up.up).iff (V.atPair Z hg.up.up (last e).up (last e.up))
  exact d.congr fun _ => ⟨fun ⟨_,rfl,h⟩ => h,fun h => ⟨_,rfl,h⟩⟩

/-- An internal well-ordered family of subsets of B and its literal
union. F is a graph, R its range. Both are objects of M. -/
def UnionStep (M : Sets) (G H p I B : M.obj) : Prop :=
  ∃ W F R, WellOrders M W I ∧ M.Map F I (M.power B) ∧
    (∀ t, M.mem t I → Slice M G p t (M.app F t)) ∧
    (∀ S, M.mem S R ↔ ∃ t, M.mem t I ∧ M.app F t = S) ∧
    ∀ q, M.mem q (M.sUnion R) ↔ M.atPair H p q

theorem union_step (Z : ZF M) {G H p I B W : M.obj} (proj : Project M G H)
    (wo : WellOrders M W I) (bound : ∀ t q, M.atPair G (M.ordered p t) q → M.mem t I ∧ M.mem q B) :
    UnionStep M G H p I B := by
  let s := push G (push p (fun _ => I))
  let e : Env M (M.obj × M.obj × M.obj) := ⟨fun v => push v.2.2 (push v.2.1 (push v.1 s))⟩
  have X : V e (fun v => v.2.1) := ⟨1,fun _ => rfl⟩
  have Y : V e (fun v => v.2.2) := ⟨0,fun _ => rfl⟩
  have hG : V e (fun _ => G) := ⟨3,fun _ => rfl⟩
  have hp : V e (fun _ => p) := ⟨4,fun _ => rfl⟩
  have hI : V e (fun _ => I) := ⟨5,fun _ => rfl⟩
  let r := fun t S => M.mem t I ∧ Slice M G p t S
  have d : D e (fun v => r v.2.1 v.2.2) := (X.mem hI).and (V.slice Z hG hp X Y)
  have bd : ∀ t S, r t S → M.mem t I ∧ M.mem S (M.power B) :=
    fun t _ h => ⟨h.1,(Z.power _ _).mpr fun q k => (bound t q ((h.2 q).mp k)).2⟩
  have un : ∀ t, M.mem t I → ∃ S, r t S ∧ ∀ T, r t T → T = S := by
    intro t ht
    let s' := push G (fun _ => M.ordered p t)
    have d' : D (M:=M) ⟨fun q => push q s'⟩ (fun q => M.atPair G (M.ordered p t) q) :=
      V.atPair Z ⟨1,fun _ => rfl⟩ ⟨2,fun _ => rfl⟩ ⟨0,fun _ => rfl⟩
    obtain ⟨S,hS⟩ := separate Z s' B _ d'
    have eq : Slice M G p t S := fun q => (hS q).trans
      ⟨And.right,fun h => ⟨(bound _ _ h).2,h⟩⟩
    exact ⟨S,⟨ht,eq⟩,fun _ h => Z.ext _ _ fun q => (h.2 q).trans (eq q).symm⟩
  obtain ⟨F,hF,h⟩ := graph_of Z I (M.power B) s r d bd un
  let s' := push F (fun _ => I)
  let b : Env M M.obj := ⟨fun v => push v s'⟩
  have F' : V b (fun _ => F) := ⟨1,fun _ => rfl⟩
  have I' : V b (fun _ => I) := ⟨2,fun _ => rfl⟩
  have X' : V b id := ⟨0,fun _ => rfl⟩
  have d' : D b (fun S => ∃ t, M.mem t I ∧ M.atPair F t S) := by
    apply D.ex
    exact ((last b).mem I'.up).and (V.atPair Z F'.up (last b) X'.up)
  obtain ⟨R,hR⟩ := separate Z s' (M.power B) _ d'
  have spec : ∀ S, M.mem S R ↔ ∃ t, M.mem t I ∧ M.app F t = S := by
    intro S
    rw [hR]
    exact ⟨fun ⟨_,t,ht,k⟩ => ⟨t,ht,(value Z hF k).2.symm⟩,by
      rintro ⟨t,ht,rfl⟩
      exact ⟨(hF.2 _ ht).1,t,ht,(hF.2 _ ht).2⟩⟩
  refine ⟨W,F,R,wo,hF,fun t ht => (h t ht).2,spec,?_⟩
  intro q
  rw [Z.union,proj]
  constructor
  · rintro ⟨S,hS,k⟩
    obtain ⟨t,ht,rfl⟩ := (spec _).mp hS
    exact ⟨t,((h t ht).2 q).mp k⟩
  · rintro ⟨t,k⟩
    have ht := (bound _ _ k).1
    exact ⟨_,(spec _).mpr ⟨t,ht,rfl⟩,((h t ht).2 q).mpr k⟩

end IU622
