import FiniteSpan16410
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU16410.Vec
open ZFCModel Modulus
universe u
variable {M : ZFCModel.{u}} {P : Modulus M} {A U θ : M.obj}

def Follows (P : Modulus M) (A D x : M.obj) :=
  ∀ S, Closed P A S → M.sub D S → M.mem x S

theorem defFollows {X : Type u} {C : M.Ctx X} {f g : X → M.obj} (a : DF C f) (b : DF C g) :
    DP C (fun x => Follows P A (f x) (g x)) := by
  unfold Follows
  apply DP.every
  exact (defClosed (DF.here _)).imp
    ((DP.sub a.up (DF.here _)).imp (DP.mem b.up (DF.here _)))

theorem span_small (h : M.InfiniteCard θ) (s : subset P A U) (u : M.AtMost U θ) :
    ∃ H, subset P A H ∧ Closed P A H ∧ M.sub U H ∧ M.AtMost H θ ∧
      ∀ S, Closed P A S → M.sub U S → M.sub H S := by
  obtain ⟨F,f,e⟩ := finite_subsets h u
  obtain ⟨H,b,r⟩ := M.defineSet (space P A)
    (fun x => ∃ D, M.mem D F ∧ Follows P A D x)
    (by apply DP.some; apply DP.both; vec16410; apply defFollows <;> vec16410)
    |>.elim (fun H r => show ∃ H, subset P A H ∧
        ∀ x, M.mem x H ↔ M.mem x (space P A) ∧ ∃ D, M.mem D F ∧ Follows P A D x from
        ⟨H,fun _ t => ((r _).mp t).1,r⟩)
  have valid (x : Vec P A) (D : M.obj) (d : M.mem D F) (q : Follows P A D x.code) :
      M.mem x.code H := (r _).mpr ⟨x.valid,_,d,q⟩
  refine ⟨H,b,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · exact valid 0 M.empty ((e _).mpr ⟨fun _ w => (M.laws.empty_spec _ w).elim,M.finite_empty⟩)
      fun _ k _ => k.1
  · intro x y a c
    obtain ⟨_,D,d,l⟩ := (r _).mp a
    obtain ⟨_,E,j,o⟩ := (r _).mp c
    let T := M.sUnion (M.pair D E)
    have t : M.mem T F := by
      obtain ⟨i,v⟩ := (e _).mp d
      obtain ⟨k,w⟩ := (e _).mp j
      apply (e _).mpr
      refine ⟨?_,finite_union v w⟩
      intro z hz
      obtain ⟨Z,m,p⟩ := (M.laws.union_spec _ _).mp hz
      rcases (M.laws.pair_spec _ _ _).mp m with rfl|rfl
      · exact i _ p
      · exact k _ p
    refine valid _ _ t (fun S cl a => cl.2.1 _ _ (l S cl ?_) (o S cl ?_))
    · exact fun _ w => a _ ((M.laws.union_spec _ _).mpr
        ⟨_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),w⟩)
    · exact fun _ w => a _ ((M.laws.union_spec _ _).mpr
        ⟨_,(M.laws.pair_spec _ _ _).mpr (.inr rfl),w⟩)
  · intro x a
    obtain ⟨_,D,d,l⟩ := (r _).mp a
    exact valid _ _ d fun S cl v => cl.2.2 _ (l S cl v)
  · intro x a
    have d : M.mem (M.singleton x) F := (e _).mpr
      ⟨fun _ c => ((M.singleton_iff_mem _ _).mp c).symm ▸ a,M.finite_single _⟩
    exact (r _).mpr ⟨s _ a,_,d,fun _ _ z => z _ ((M.singleton_iff_mem _ _).mpr rfl)⟩
  · obtain ⟨w,o⟩ := M.defineRel F H (Follows P A) (by apply defFollows <;> vec16410)
    apply cover_bound (r := w) h f
    · intro x v
      obtain ⟨_,D,d,q⟩ := (r x).mp v
      exact ⟨_,d,(o.2 _ _ d v).mpr q⟩
    intro D d B p
    obtain ⟨a,c⟩ := (e _).mp d
    obtain ⟨S,_,g,k,v⟩ := finite_span (P := P) (A := A) (F := D) (fun _ q => s _ (a _ q)) c
    refine ZFCModel.trans (sub_bound (b := S) ?_) (finite_low k h)
    intro z u
    obtain ⟨l,m⟩ := (p _).mp u
    exact (o.2 _ _ d l).mp m S g v
  · intro S c d z w
    obtain ⟨_,D,p,q⟩ := (r _).mp w
    exact q S c (fun _ l => d _ (((e _).mp p).1 _ l))

structure Span (P : Modulus M) (A θ : M.obj) where
  carrier : M.obj
  within : subset P A carrier
  closed : Closed P A carrier
  small : M.AtMost carrier θ

def Span.has (H : Span P A θ) (x : Vec P A) := M.mem x.code H.carrier
theorem Span.zero (H : Span P A θ) : H.has 0 := H.closed.1
theorem Span.add (H : Span P A θ) {x y} (a : H.has x) (b : H.has y) : H.has (x+y) :=
  H.closed.2.1 _ _ a b
theorem Span.neg (H : Span P A θ) {x} (a : H.has x) : H.has (-x) := H.closed.2.2 _ a

theorem Span.scale_mem (H : Span P A θ) {x} (a : H.has x) (n : M.N) :
    H.has (scale n x) := by
  refine N.ind (P := fun i => M.mem (scale i x).code H.carrier) (by vec16410) ?_ ?_ n
  · rw [scale0]; exact H.zero
  · intro i ih; rw [scaleS]; exact H.add ih a

theorem generate {D} (h : M.InfiniteCard θ) (u : M.AtMost D θ)
    (a : M.obj → Vec P A) (da : DV (singleC M) a) :
    ∃ H : Span P A θ, (∀ i, M.mem i D → H.has (a i)) ∧
      ∀ S, Closed P A S → (∀ i, M.mem i D → M.mem (a i).code S) → M.sub H.carrier S := by
  obtain ⟨f,k,e⟩ := M.func D (space P A) (fun i => (a i).code) da.code
    (fun _ _ => (a _).valid)
  obtain ⟨U,r⟩ := M.defineSet (space P A) (fun x => ∃ i, M.mem i D ∧ M.ev f i = x)
    (by vec16410)
  have sub : subset P A U := fun _ q => ((r _).mp q).1
  have low : M.AtMost U θ := by
    obtain ⟨R,v⟩ := M.defineRel U D (fun x i => M.ev f i = x) (by vec16410)
    exact ZFCModel.trans (disjoint_codes v (fun _ q => ((r _).mp q).2)
      (fun _ _ _ _ _ _ b c => b.symm.trans c)) u
  obtain ⟨T,b,c,v,l,j⟩ := span_small h sub low
  refine ⟨⟨T,b,c,l⟩,fun i p => v _ ((r _).mpr ⟨(a i).valid,i,p,e _ p⟩),fun S g o => j S g ?_⟩
  intro y m
  obtain ⟨_,i,d,rfl⟩ := (r _).mp m
  rw [e _ d]
  exact o _ d

end IU16410.Vec
