import NativeLockFusion1634

/-! Ground tests of agreement on partial records. Each test only reads
the indicated coordinates, so restrictions and products use the same
internally computed signatures. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}

structure Mask (V : ZFCModel.{0}) (k : V.obj) (ok : V.obj → Prop) where
  X : V.obj
  L : V.obj → V.obj → Prop
  N : V.obj → V.obj → Prop
  pos : Internal2 V L
  neg : Internal2 V N
  narrow : ∀ p, ok p → Narrow V k (L p) ∧ Narrow V k (N p)
  disj : ∀ p, ok p → ∀ x, L p x → ¬N p x

namespace Mask
variable {U W : V.obj → Prop}

def Fits (a : Mask V k U) (p q : V.obj) :=
  ∀ x, V.mem x a.X → a.L p x → ¬a.N q x

theorem signed {P : Poset V} (a : Mask V k P.valid)
    (m : ∀ p q, P.valid p → P.valid q → a.Fits p q → Compatible P p q) :
    SignedOrder P k := by
  refine ⟨a.X,a.L,a.N,a.pos,a.neg,a.narrow,a.disj,?_⟩
  intro p q hp hq no
  by_contra bad
  exact no (m p q hp hq fun x h i j => bad ⟨x,h,i,j⟩)

def pull (a : Mask V k U) {f : V.obj → V.obj} (d : InternalFn V f)
    (j : ∀ p, W p → U (f p)) : Mask V k W :=
  ⟨a.X,fun p => a.L (f p),fun p => a.N (f p),
    fun i => a.pos (d i),fun i => a.neg (d i),
    fun _ h => a.narrow _ (j _ h),fun _ h => a.disj _ (j _ h)⟩

theorem together (ik : V.InfiniteCard k) (a b : Mask V k U) :
    ∃ c : Mask V k U, ∀ p q, c.Fits p q → a.Fits p q ∧ b.Fits p q := by
  obtain ⟨X,x⟩ := V.cartesian V.two (join V a.X b.X)
  let f := fun p => V.ordered p p
  let L := fun p => bothSigns V a.L b.L (f p)
  let N := fun p => bothSigns V a.N b.N (f p)
  have s (p) (hp : U p) : Narrow V k (L p) ∧ Narrow V k (N p) :=
    ⟨both_narrow ik (a.narrow _ hp).1 (b.narrow _ hp).1,
     both_narrow ik (a.narrow _ hp).2 (b.narrow _ hp).2⟩
  have d (p) (hp : U p) (z) (u : L p z) (v : N p z) : False := by
    simp only [L,N,f,bothSigns,π₀_pair,π₁_pair] at u v
    rcases u with ⟨l,u⟩|⟨l,u⟩ <;> rcases v with ⟨r,v⟩|⟨r,v⟩
    · exact a.disj _ hp _ u v
    · exact (two_tags V).2.2 (ordered_inj (M:=V) (l.symm.trans r)).1
    · exact (two_tags V).2.2 (ordered_inj (M:=V) (r.symm.trans l)).1
    · exact b.disj _ hp _ u v
  refine ⟨⟨X,L,N,fun i j => bothDP a.pos b.pos (i.ordered i) j,
    fun i j => bothDP a.neg b.neg (i.ordered i) j,s,d⟩,?_⟩
  intro p q h
  change ∀ z, V.mem z X → L p z → ¬N q z at h
  constructor
  · intro z hz l n
    have m := (x _).mpr ⟨_,_,(two_tags V).1,(join_iff _ _ _ _).mpr (.inl hz),rfl⟩
    apply h _ m
    · simp only [L,bothSigns,f,π₀_pair,π₁_pair]; exact .inl ⟨trivial,l⟩
    · simp only [N,bothSigns,f,π₀_pair,π₁_pair]; exact .inl ⟨trivial,n⟩
  · intro z hz l n
    have m := (x _).mpr ⟨_,_,(two_tags V).2.1,(join_iff _ _ _ _).mpr (.inr hz),rfl⟩
    apply h _ m
    · simp only [L,bothSigns,f,π₀_pair,π₁_pair]; exact .inr ⟨trivial,l⟩
    · simp only [N,bothSigns,f,π₀_pair,π₁_pair]; exact .inr ⟨trivial,n⟩

theorem bound (ik : V.InfiniteCard k) {H : V.obj} (n : V.Next k K) (m : V.Next K H)
    (a : V.Equinum (V.power k) K) (b : V.Equinum (V.power K) H)
    (s : Mask V k U) (u : ∀ p, V.mem p A → U p)
    (eq : ∀ p q, V.mem p A → V.mem q A → s.Fits p q → p = q) : V.AtMost A K := by
  obtain ⟨L,t⟩ := V.defineRel A s.X s.L (s.pos (DF.here _).up (DF.here _))
  obtain ⟨N,r⟩ := V.defineRel A s.X s.N (s.neg (DF.here _).up (DF.here _))
  have z (F : V.obj → V.obj → Prop) (R : V.obj) (d : V.Rel A s.X R F)
      (size : ∀ p, U p → Narrow V k (F p)) : Width V s.X A R k := by
    intro p hp
    obtain ⟨S,hS,g⟩ := size _ (u _ hp)
    obtain ⟨T,l⟩ := V.defineSet s.X (fun x => V.atPair R p x) (by slots1634)
    refine ⟨T,l,IU16410.ZFCModel.trans (sub_bound ?_) hS⟩
    intro x hx
    obtain ⟨w,e⟩ := (l _).mp hx
    exact g _ ((d.2 _ _ hp w).mp e)
  apply word_bound ik n m a b (X:=s.X) (L:=L) (N:=N)
  refine ⟨z _ _ t (fun _ h => (s.narrow _ h).1),z _ _ r (fun _ h => (s.narrow _ h).2),?_,?_⟩
  · exact fun _ i _ h l v => s.disj _ (u _ i) _ ((t.2 _ _ i h).mp l) ((r.2 _ _ i h).mp v)
  · intro i p hi hp ne
    by_contra no
    exact ne (eq _ _ hi hp fun _ h l v => no ⟨_,h,(t.2 _ _ hi h).mpr l,(r.2 _ _ hp h).mpr v⟩)
end Mask
end Lock
end
end IU1634.Native
