import NativeWorlds1634

/-! Work in ordinary membership ZFC, before interpreting the three
distinguished higher cardinals. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
namespace IU1634.Bare
open IU16410 (Sets push)
open IU16410.CohenRealization.Weak
open IU1634.Syntax (OrdinaryZFC)
variable {M : Sets.{0}} (h : OrdinaryZFC M) {A B C a b i k : M.obj}

theorem dOrd (M : Sets.{0}) (i : Nat) : D M (fun s => M.Ordinal (s i)) := by
  unfold Sets.Ordinal Sets.isTrans Sets.sub
  weak16410

theorem ord_down (u : M.Ordinal A) (v : M.mem a A) : M.Ordinal a :=
  ⟨u.2.1 _ v,fun _ w => u.2.1 _ (u.1 _ v _ w),
    fun x y g e => u.2.2 x y (u.1 _ v _ g) (u.1 _ v _ e)⟩

include h
theorem ord_succ (u : M.Ordinal A) : M.Ordinal (M.succ A) := by
  have member (x) := weak_mem_succ h.toFragment A x
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy
    apply (member y).mpr
    rcases (member _).mp hx with m|rfl
    · exact .inl (u.1 x m _ hy)
    · exact .inl hy
  · intro x hx
    rcases (member _).mp hx with m|rfl
    · exact u.2.1 _ m
    · exact u.1
  · intro x y hx hy
    rcases (member _).mp hx with m|rfl
    · rcases (member _).mp hy with n|rfl
      · exact u.2.2 _ _ m n
      · exact .inr (.inl m)
    rcases (member _).mp hy with n|rfl
    · exact .inr (.inr n)
    · exact .inl rfl

theorem omega_ord : M.Ordinal M.omega := by
  obtain ⟨S,s⟩ := cut h.toFragment M.omega (env M.empty) _ (dOrd M 0)
  have read (x) : M.mem x S ↔ M.mem x M.omega ∧ M.Ordinal x := s x
  have z : M.Ordinal M.empty := by
    unfold Sets.Ordinal Sets.isTrans
    exact ⟨fun x m => (h.empty_spec _ m).elim,fun x m => (h.empty_spec _ m).elim,
      fun x _ m => (h.empty_spec _ m).elim⟩
  have sub : M.sub M.omega S := h.infinity.2 S
    ⟨(read _).mpr ⟨h.infinity.1.1,z⟩,fun x m =>
      (read _).mpr ⟨h.infinity.1.2 _ ((read _).mp m).1,ord_succ h ((read _).mp m).2⟩⟩
  have all (x) (m : M.mem x M.omega) := ((read x).mp (sub x m)).2
  obtain ⟨T,t⟩ := cut h.toFragment M.omega (env M.omega) _ (D.sub M 0 1)
  have atT (x) : M.mem x T ↔ M.mem x M.omega ∧ M.sub x M.omega := t x
  have every := h.infinity.2 T (by
    refine ⟨(atT _).mpr ⟨h.infinity.1.1,fun _ m => (h.empty_spec _ m).elim⟩,?_⟩
    intro x m
    obtain ⟨hx,sm⟩ := (atT _).mp m
    exact (atT _).mpr ⟨h.infinity.1.2 _ hx,fun _ hm =>
      ((weak_mem_succ h.toFragment _ _).mp hm).elim (sm _) (fun e => e.symm ▸ hx)⟩)
  exact ⟨fun x m => ((atT _).mp (every x m)).2,fun x m => (all x m).1,
    fun x y u v => weak_compare_ord h.toFragment (all x u) (all y v)⟩

theorem larger (u : M.Ordinal a) (v : M.Ordinal b) (n : ¬M.mem b a) :
    a = b ∨ M.mem a b :=
  (weak_compare_ord h.toFragment u v).elim Or.inl (fun d => .inr (d.resolve_right n))

theorem compose (p : M.Equinum A B) (q : M.Equinum B C) : M.Equinum A C := by
  obtain ⟨f,fm,fi,fo⟩ := p
  obtain ⟨g,gm,gi,go⟩ := q
  let R : Relation M := fun s x z => ∃ y, M.atPair (s 0) x y ∧ M.atPair (s 1) y z
  have d : Coded M R := by
    intro ι x y
    apply D.some
    exact (D.atPair h.toValOperations (ι 0+1) (x+1) 0).both
      (D.atPair h.toValOperations (ι 1+1) 0 (y+1))
  let s := push f (env g)
  have eval {x z} (r : R s x z) : M.app g (M.app f x) = z := by
    obtain ⟨y,a,b⟩ := r
    rw [(weak_map_fields h.toValOperations fm a).2.2,(weak_map_fields h.toValOperations gm b).2.2]
  have tot (x) (hx : M.mem x A) : ∃! z, R s x z :=
    ⟨_,⟨_,(fm.2 _ hx).2,(gm.2 _ (fm.2 _ hx).1).2⟩,fun _ r => (eval r).symm⟩
  obtain ⟨F,k,r⟩ := functional_graph h.toFragment A C d s tot (fun _ _ _ ⟨_,_,m⟩ =>
    (weak_map_fields h.toValOperations gm m).2.1)
  have m := k.toMap h.toValOperations
  have e (x) (hx : M.mem x A) := eval ((r x hx _).mp (m.2 _ hx).2)
  refine ⟨F,m,?_,?_⟩
  · intro x y hx hy j
    exact fi _ _ hx hy (gi _ _ (fm.2 _ hx).1 (fm.2 _ hy).1
      ((e _ hx).trans (j.trans (e _ hy).symm)))
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := go _ hz
    obtain ⟨x,hx,rfl⟩ := fo _ hy
    exact ⟨x,hx,(e x hx).symm⟩

theorem equiD (i j : Nat) : D M (fun s => M.Equinum (s i) (s j)) := by
  have d : D M (fun s => ∃ f, Graph M (s i) (s j) f ∧
      (∀ x y z, M.atPair f x z → M.atPair f y z → x = y) ∧
      (∀ y, M.mem y (s j) → ∃ x, M.atPair f x y)) := by
    apply D.some
    apply D.both (D.graph h.toValOperations (i+1) (j+1) 0)
    apply D.both
    · apply D.every
      apply D.every
      apply D.every
      exact (D.atPair h.toValOperations 3 2 0).imp
        ((D.atPair h.toValOperations 3 1 0).imp (D.equal M 2 1))
    · apply D.every
      apply D.imp (D.atom M 0 (j+2))
      exact D.some (D.atPair h.toValOperations 2 0 1)
  apply d.congr
  intro s
  constructor
  · rintro ⟨f,g,inj,onto⟩
    have fm := g.toMap h.toValOperations
    refine ⟨f,fm,?_,?_⟩
    · intro x y hx hy eq
      exact inj _ _ _ (fm.2 _ hx).2 (eq.symm ▸ (fm.2 _ hy).2)
    · intro y hy
      obtain ⟨x,a⟩ := onto _ hy
      exact ⟨x,(g.fields h.toValOperations a).1,g.app_eq h.toValOperations a⟩
  · rintro ⟨f,fm,inj,onto⟩
    refine ⟨f,⟨?_,?_⟩,?_,?_⟩
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := fm.1 _ hz
      exact ⟨x,_,hx,(fm.2 _ hx).1,rfl⟩
    · exact fun _ hx => ⟨_,(fm.2 _ hx).2,fun _ e => (weak_map_fields h.toValOperations fm e).2.2.symm⟩
    · intro x y z a b
      obtain ⟨hx,_,i⟩ := weak_map_fields h.toValOperations fm a
      obtain ⟨hy,_,j⟩ := weak_map_fields h.toValOperations fm b
      exact inj _ _ hx hy (i.trans j.symm)
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := onto _ hy
      exact ⟨x,(fm.2 _ hx).2⟩

theorem cardD (i : Nat) : D M (fun s => M.Card (s i)) := by
  apply D.both (dOrd M i)
  apply D.every
  exact (D.atom M 0 (i+1)).imp (equiD h 0 (i+1)).neg

end IU1634.Bare
