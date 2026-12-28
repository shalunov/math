import NativeEmbedding1634

/-! Internal omega is the least inductive set. A missing natural would
give, densely, a least possible failure in an internal subset of omega.
No external standardness of omega is used. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU1634.Native
open IU16410 (ZFCModel push)
open IU16410.ZFCModel IU11121.Forcing
variable {V : ZFCModel.{0}} {P : Poset V} {G : Set V.obj}
  {o a p n : V.obj} {X : Type} {C : V.Ctx X} {f r : X → V.obj}

def missing (P : Poset V) (o a p n : V.obj) :=
  Misses P (fun t => InName P t (canon V o n) a) p

theorem missingDP (c : Coded V P) (o a : V.obj) (i : DF C f) (j : DF C r) :
    DP C (fun x => missing P o a (f x) (r x)) := by
  apply DP.every
  apply DP.imp (refinesDP c (DF.here _) i.up)
  exact (inNameDP c (DF.here _) (canonDF o j.up) (DF.const _ a)).neg

theorem missing_mono {q : V.obj} (m : missing P o a p n) (l : Refines P q p) :
    missing P o a q n := fun _ h => m _ (h.trans l)

theorem missing_at (g : Generic P G) (e : ¬g.mem (inc g o n) (g.name a)) :
    ∃ p ∈ G, missing P o a p n := by
  obtain ⟨q,hq,m|z⟩ := g.decide (push (canon V o n) (fun _ => a)) (.mem 0 1)
  · exact (e (show Member P G (canon V o n) a from ⟨q,hq,m⟩)).elim
  exact ⟨q,hq,z⟩

def firstMiss (P : Poset V) (o a p : V.obj) :=
  ∃ n, V.mem n V.omega ∧ missing P o a p n ∧
    ∀ m q, V.mem m n → Refines P q p → ¬missing P o a q m

theorem firstMissDP (c : Coded V P) (o a : V.obj) : DP (singleC V) (firstMiss P o a) := by
  apply DP.some
  apply DP.both
  · slots1634
  apply DP.both (missingDP c o a (DF.input _).up (DF.here _))
  apply DP.every
  apply DP.every
  apply DP.imp
  · slots1634
  apply DP.imp (refinesDP c (DF.here _) (DF.input _).up.up.up)
  exact (missingDP c o a (DF.here _) (DF.here _).up).neg

theorem least_missing (c : Coded V P) (hp : P.valid p)
    (h : V.mem n V.omega) (m : missing P o a p n) :
    ∃ q, Refines P q p ∧ firstMiss P o a q := by
  obtain ⟨S,s⟩ := V.defineSet V.omega (fun x => ∃ q, Refines P q p ∧ missing P o a q x)
    (by
      apply DP.some
      exact (refinesDP c (DF.here _) (DF.const _ p)).both
        (missingDP c o a (DF.here _) (DF.input _).up))
  have ne := (s n).mpr ⟨h,p,self hp,m⟩
  obtain ⟨x,hx,min⟩ := V.laws.foundation S (fun e => V.laws.empty_spec n (e ▸ ne))
  obtain ⟨xw,q,l,k⟩ := (s _).mp hx
  exact ⟨q,l,x,xw,k,fun y t hy u r =>
    min _ hy ((s _).mpr ⟨V.omega_ord.1 _ xw _ hy,t,u.trans l,r⟩)⟩

theorem minimal_failure (c : Coded V P) (g : Generic P G)
    (h : V.mem n V.omega) (e : ¬g.mem (inc g o n) (g.name a)) :
    ∃ x, V.mem x V.omega ∧ ¬g.mem (inc g o x) (g.name a) ∧
      ∀ y, V.mem y x → g.mem (inc g o y) (g.name a) := by
  obtain ⟨p,hp,m⟩ := missing_at g e
  obtain ⟨q,hq,x,hx,k,min⟩ :=
    g.meet_below hp (ground_decides c g (firstMissDP c o a))
      (fun _ l => least_missing c l.1 h (missing_mono m l))
  refine ⟨x,hx,?_,?_⟩
  · intro u
    obtain ⟨t,ht,i⟩ := (show Member P G (canon V o x) a from u)
    obtain ⟨z,_,l,r⟩ := g.directed q hq t ht
    exact k z l (i.mono r)
  · intro y hy
    by_contra u
    obtain ⟨t,ht,i⟩ := missing_at g u
    obtain ⟨z,_,l,r⟩ := g.directed q hq t ht
    exact min y z hy l (missing_mono i r)

theorem infinity (c : Coded V P) (g : Generic P G) (h : o ∈ G) (b d k : g.Domain) :
    let E := operations c g (inc g o V.omega) b d k
    E.inductiveSet E.omega ∧ ∀ t, E.inductiveSet t → E.sub E.omega t := by
  let E := operations c g (inc g o V.omega) b d k
  have law := fragment c g (inc g o V.omega) b d k
  have empty : inc g o V.empty = E.empty := by
    apply law.ext
    intro z
    exact ⟨fun m => by
      obtain ⟨x,hx,_⟩ := (inc_members g h _ _).mp m
      exact (V.laws.empty_spec _ hx).elim,fun m => (law.empty_spec _ m).elim⟩
  have succ (x : V.obj) : inc g o (V.succ x) = E.succ (inc g o x) := by
    apply law.ext
    intro y
    change g.Domain at y
    refine Iff.trans ?_ (IU16410.CohenRealization.Weak.adjoin_iff law (inc g o x) (inc g o x) y).symm
    change g.mem y _ ↔ g.mem y (inc g o x) ∨ y = inc g o x
    rw [inc_members g h,inc_members g h]
    constructor
    · rintro ⟨z,hz,rfl⟩
      rcases (V.mem_succ _ _).mp hz with m|rfl
      · exact .inl ⟨z,m,rfl⟩
      · exact .inr rfl
    · rintro (⟨z,hz,rfl⟩|rfl)
      · exact ⟨z,(V.mem_succ _ _).mpr (.inl hz),rfl⟩
      · exact ⟨x,(V.mem_succ _ _).mpr (.inr rfl),rfl⟩
  change E.inductiveSet E.omega ∧ ∀ t, E.inductiveSet t → E.sub E.omega t
  refine ⟨⟨empty ▸ (inc_mem c g h _ _).mpr V.laws.infinity.1.1,?_⟩,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := (inc_members g h _ _).mp hx
    rw [← succ]
    exact (inc_mem c g h _ _).mpr (V.laws.infinity.1.2 _ hi)
  · intro t ht x hx
    obtain ⟨a,rfl⟩ := (readback g).2.1 t
    obtain ⟨i,hi,rfl⟩ := (inc_members g h _ _).mp hx
    by_contra bad
    obtain ⟨j,hj,m,prev⟩ := minimal_failure c g hi bad
    rcases V.pred j hj with rfl|⟨u,_,rfl⟩
    · exact m (empty.symm ▸ ht.1)
    · rw [succ] at m
      exact m (ht.2 _ (prev _ ((V.mem_succ _ _).mpr (.inr rfl))))

end IU1634.Native
