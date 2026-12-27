import AllNameProducts1794

/-! Ground certificates for bounded graph tests. The assignment of
names is allowed to vary, and all parameters in a separating formula
are ground sets. No external satisfaction relation is assumed. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}
variable {P B : Type (u+1)} [PartialOrder P] [CompleteBooleanAlgebra B]
  {e : Presentation P B} {k : P → Obj.{u}}
variable {T S : Obj.{u}}

abbrev Env := ℕ → Obj.{u}

def Valid (T C : Obj.{u}) (v : Env.{u}) :=
  ∀ i, v i ∈ T ∧ IsName C (v i)

def values (C g : Obj.{u}) (v : Env.{u}) : Env.{u} := fun i => evalAt C g (v i)
def put (v : Env.{u}) (j : ℕ) (x : Obj.{u}) : Env.{u} := fun i => if i = j then x else v i

def Stable (f : Env.{u} → Prop) := ∀ v w : Env.{u}, (∀ i, (v i).Equiv (w i)) → (f v ↔ f w)

def Test (V C g T : Obj.{u}) (k : P → Obj.{u}) (f : Env.{u} → Prop) :=
  Stable f ∧ ∃ D : Env.{u} → Obj.{u} → Prop,
    (∀ (X : Type (u+2)) (v : X → Env.{u}), (∀ i, Term V (fun t => v t i)) →
      ∀ p, Term V p → Formula V (fun t => D (v t) (p t))) ∧
    (∀ v p q, PSet.Equiv p q → D v p → D v q) ∧
    ∀ v, Valid T C v → (f (values C g v) ↔ ∃ p, k p ∈ g ∧ D v (k p))

theorem relDef {X : Type (u+2)} {a b p : X → Obj.{u}} (hs : S ∈ V)
    (ha : Term V a) (hb : Term V b) (hp : Term V p) :
    Formula V (fun t => Rel S (a t) (b t) (p t)) :=
  .disj (.mem (.pair (.pair ha hb) hp) (.param hs)) (.mem (.pair (.pair hb ha) hp) (.param hs))

theorem posDef {X : Type (u+2)} {a b p : X → Obj.{u}} (ht : T ∈ V) (hc : C ∈ V)
    (hr : R ∈ V) (hs : S ∈ V) (ha : Term V a) (hb : Term V b) (hp : Term V p) :
    Formula V (fun t => Possible T C R S (a t) (b t) (p t)) := by
  unfold Possible
  apply Formula.some (.param ht)
  apply Formula.some (.param hc)
  refine .conj (.mem (.pair (.lift .here) .here) (.lift (.lift hb)))
    (.conj (.mem (.pair (.lift (.lift hp)) .here) (.param hr)) ?_)
  exact relDef hs (.lift (.lift ha)) (.lift .here) (.lift (.lift hp))

namespace Bound
variable (l : Bound V C R g e k T S) {f h : Env.{u} → Prop}
include l

theorem eqTest (i j : ℕ) : Test V C g T k (fun v => (v i).Equiv (v j)) := by
  refine ⟨fun v w u => ⟨fun h => (u i).symm.trans (h.trans (u j)),
    fun h => (u i).trans (h.trans (u j).symm)⟩,fun v p => Rel S (v i) (v j) p,
    fun _ _ hv _ hp => relDef l.s (hv i) (hv j) hp,
    fun _ _ _ ep h => h.move (.refl _) (.refl _) ep,?_⟩
  intro v hv
  obtain ⟨hi,ni⟩ := hv i
  obtain ⟨hj,nj⟩ := hv j
  have ei := pack_tree l.o l.ref ni
  have ej := pack_tree l.o l.ref nj
  refine (l.set_atoms (l.d.trans l.t hi) ni (l.d.trans l.t hj) nj).1.symm.trans ?_
  refine exists_congr fun p => and_congr_right fun _ => ?_
  exact (fixed_beq l.o l.ref l.tr l.fixed (principal_tree _ _ _) (principal_tree _ _ _)
    ((PSet.Mem.congr_left ei).mpr hi) ((PSet.Mem.congr_left ej).mpr hj) p).symm.trans
    ⟨fun h => h.move ei ej (.refl _),fun h => h.move ei.symm ej.symm (.refl _)⟩

theorem memTest (i j : ℕ) : Test V C g T k (fun v => v i ∈ v j) :=
  ⟨fun _ _ h => (PSet.Mem.congr_left (h i)).trans (PSet.Mem.congr_right (h j)),
    fun v p => Possible T C R S (v i) (v j) p,
    fun _ _ hv _ hp => posDef l.t l.c l.r l.s (hv i) (hv j) hp,
    fun _ _ _ ep => Possible.condition ep,
    fun _ hv => l.member (hv i).1 (hv i).2 (hv j).1 (hv j).2⟩

theorem andTest (hf : Test V C g T k f) (hh : Test V C g T k h) :
    Test V C g T k (fun v => f v ∧ h v) := by
  obtain ⟨sf,F,df,ef,rf⟩ := hf
  obtain ⟨sh,H,dh,eh,rh⟩ := hh
  refine ⟨fun v w u => and_congr (sf v w u) (sh v w u),
    fun v p => (∃ q ∈ C, pairSet p q ∈ R ∧ F v q) ∧ (∃ q ∈ C, pairSet p q ∈ R ∧ H v q),
    ?_,?_,?_⟩
  · intro X v hv p hp
    apply Formula.conj
    · apply Formula.some (.param l.c)
      exact .conj (.mem (.pair (.lift hp) .here) (.param l.r))
        (df _ (fun t : X × Obj.{u} => v t.1) (fun i => .lift (hv i)) _ .here)
    · apply Formula.some (.param l.c)
      exact .conj (.mem (.pair (.lift hp) .here) (.param l.r))
        (dh _ (fun t : X × Obj.{u} => v t.1) (fun i => .lift (hv i)) _ .here)
  · rintro v p q ep ⟨⟨x,hx,le,fx⟩,y,hy,le',fy⟩
    exact ⟨⟨_,hx,(PSet.Mem.congr_left (pairSet_congr ep (.refl _))).mp le,fx⟩,
      _,hy,(PSet.Mem.congr_left (pairSet_congr ep (.refl _))).mp le',fy⟩
  · intro v hv
    dsimp only
    rw [rf v hv,rh v hv]
    constructor
    · rintro ⟨⟨p,hp,fp⟩,q,hq,fq⟩
      obtain ⟨s,hs,sp,sq⟩ := l.directed hp hq
      exact ⟨_,hs,⟨_,l.o.inside _,(l.o.order _ _).mpr sp,fp⟩,_,l.o.inside _,
        (l.o.order _ _).mpr sq,fq⟩
    · rintro ⟨s,hs,⟨p,hp,sp,fp⟩,q,hq,sq,fq⟩
      obtain ⟨i,ei⟩ := (l.o.carrier _).mp hp
      obtain ⟨j,ej⟩ := (l.o.carrier _).mp hq
      exact ⟨⟨i,(PSet.Mem.congr_left ei).mp (l.gen.2.2.1 _ hs _ hp sp),ef _ _ _ ei fp⟩,
        j,(PSet.Mem.congr_left ej).mp (l.gen.2.2.1 _ hs _ hq sq),eh _ _ _ ej fq⟩

theorem notTest (hf : Test V C g T k f) : Test V C g T k (fun v => ¬ f v) := by
  obtain ⟨sf,F,df,ef,rf⟩ := hf
  let A (v : Env.{u}) (s : Obj.{u}) := ∃ q ∈ C, pairSet s q ∈ R ∧ F v q
  have da (X : Type (u+2)) (v : X → Env.{u}) (hv : ∀ i, Term V (fun t => v t i))
      (p : X → Obj.{u}) (hp : Term V p) : Formula V (fun t => A (v t) (p t)) := by
    unfold A
    apply Formula.some (.param l.c)
    exact .conj (.mem (.pair (.lift hp) .here) (.param l.r))
      (df _ (fun t : X × Obj.{u} => v t.1) (fun i => .lift (hv i)) _ .here)
  refine ⟨fun v w h => not_congr (sf v w h),fun v p => ∀ q ∈ C, pairSet q p ∈ R → ¬A v q,
    ?_,?_,?_⟩
  · intro X v hv p hp
    apply Formula.every (.param l.c)
    exact .imp (.mem (.pair .here (.lift hp)) (.param l.r))
      (.neg (da _ (fun t : X × Obj.{u} => v t.1) (fun i => .lift (hv i)) _ .here))
  · intro v p q e' h z hz he
    exact h _ hz ((PSet.Mem.congr_left (pairSet_congr (.refl _) e')).mpr he)
  · intro v hv
    dsimp only
    rw [rf _ hv]
    constructor
    · intro hn
      have fm : Formula V (A v) := da _ (fun _ : Obj.{u} => v)
        (fun i => .param (l.d.trans l.t (hv i).1)) _ .root
      rcases l.toContext.decide _ fm with ⟨p,hp,z,hz,le,fz⟩|⟨p,hp,h⟩
      · obtain ⟨q,eq⟩ := (l.o.carrier _).mp hz
        exact (hn ⟨q,(PSet.Mem.congr_left eq).mp (l.gen.2.2.1 _ hp _ hz le),ef _ _ _ eq fz⟩).elim
      refine ⟨_,hp,?_⟩
      rintro z hz le ⟨y,hy,hzy,fy⟩
      obtain ⟨q,eq⟩ := (l.o.carrier _).mp hz
      exact h q ((l.o.order _ _).mp ((PSet.Mem.congr_left (pairSet_congr eq (.refl _))).mp le))
        ⟨_,hy,(PSet.Mem.congr_left (pairSet_congr eq (.refl _))).mp hzy,fy⟩
    · rintro ⟨p,hp,h⟩ ⟨q,hq,fq⟩
      obtain ⟨s,_,sp,sq⟩ := l.directed hp hq
      exact h _ (l.o.inside _) ((l.o.order _ _).mpr sp) ⟨_,l.o.inside _,(l.o.order _ _).mpr sq,fq⟩

end Bound
end IU1794.Extension.Internal.Ordinary.Total
end
