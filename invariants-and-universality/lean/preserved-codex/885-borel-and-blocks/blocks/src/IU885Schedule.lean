import IU885LeastBlock

/-! The endpoint and clopen event are selected internally as functions
of the starting index. Errors come from a telescoping internal schedule. -/
namespace InvariantsUniversality.Internal884.Q885
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Fair
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {Q W p ρ m n n' A B D E g L i j z : M}
noncomputable section

def charge (a : Amount M) : Price M := IU822Internal.Fair.Q.fee (half M).pos a

theorem charge_bound (a : Amount M) : 0 < charge a ∧ charge a < 1 := by
  have l : charge a ≤ IU822Internal.Fair.Q.spent (half M).pos a + charge a := by
    simpa only [zero_add] using IU822Internal.Fair.Q.add_le_add (IU822Internal.Fair.Q.spent (half M).pos a).nonneg (le_refl (charge a))
  exact ⟨IU822Internal.Fair.Q.fee_pos _ _,lt_of_le_of_lt
    ((l.trans (IU822Internal.Fair.Q.spent_step _ a)).trans (IU822Internal.Fair.Q.spent_le _ a.next)) (half_lt M)⟩

def PriceAt (m z : M) := ∃ i j k d p a b, IsSucc m i ∧ IsSucc i j ∧
  IU845.Mul ωₘ (half M).b.val i k ∧ IU845.Mul ωₘ k j d ∧
  IsOP (1 : Amount M).val d p ∧ IU845.SumFrac ωₘ (code (half M)) p a b ∧ IsOP a b z

theorem price_at (a : Amount M) : PriceAt a.val (code (half M+charge a)) := by
  have mul (x y : Amount M) : IU845.Mul ωₘ x.val y.val (x*y).val :=
    (mul_agree (nat822.mp x.ok) (nat822.mp y.ok)).mpr (x.muls y)
  exact ⟨_,_,_,_,_,_,_,a.is_next,a.next.is_next,mul (half M).b a.next,mul ((half M).b * a.next) a.next.next,op_spec.mpr rfl,
    sum_pair (half M) (charge a),op_spec.mpr rfl⟩

theorem PriceAt.unique {z' : M} (a : PriceAt m z) (b : PriceAt m z') : z = z' := by
  have Z := IU851.Join.host (model M)
  have w := IU851.Join.sameOmega (model M)
  obtain ⟨_,_,_,_,_,_,_,i,j,k,d,t,r,v⟩ := a
  obtain ⟨_,_,_,_,_,_,_,i',j',k',d',t',r',v'⟩ := b
  obtain rfl := (succ_eq i).trans (succ_eq i').symm
  obtain rfl := (succ_eq j).trans (succ_eq j').symm
  obtain rfl := k.unique Z w k'
  obtain rfl := d.unique Z w d'
  obtain rfl := (op_spec.mp t).trans (op_spec.mp t').symm
  obtain ⟨rfl,rfl⟩ := sum_unique r r'
  exact (op_spec.mp v).trans (op_spec.mp v').symm

def ChosenBlock (g ρ m n A : M) :=
  ∃ z i D, PriceAt m z ∧ FirstSplit g ρ m (code (half M)) z n i ∧
    (∀ r, r ∈ₘ D → Sub r n) ∧ ListNumber g D i ∧ Span m n D A

theorem ChosenBlock.unique (u : WordIndex L g) (a : ChosenBlock g ρ m n A)
    (b : ChosenBlock g ρ m n' B) : n = n' ∧ A = B := by
  obtain ⟨_,_,_,l,i,t,k,r⟩ := a
  obtain ⟨_,_,_,l',i',t',k',r'⟩ := b
  obtain rfl := l.unique l'
  obtain ⟨rfl,rfl⟩ := i.unique i'
  obtain rfl := u.decode i.1.1 (fun _ h => power_spec.mpr (t _ h))
    (fun _ h => power_spec.mpr (t' _ h)) k k'
  exact ⟨rfl,r.unique r'⟩

theorem ChosenBlock.info (a : ChosenBlock g ρ m n A) :
    n ∈ₘ ωₘ ∧ m ∈ₘ n ∧ OpenBits ωₘ A ∧ ∃ D, Span m n D A := by
  obtain ⟨_,D',D,_,e,_,_,r⟩ := a
  exact ⟨e.1.1,e.1.2.1.1,r.is_open e.1.1,D,r⟩

theorem RepresentativeLaw.chosen (h : RepresentativeLaw Q p W ρ) (b : QuotientProjection Q p)
    (w : Nonprincipal Q W) (u : WordIndex L g) (a : m ∈ₘ ωₘ) :
    ∃ n A, ChosenBlock g ρ m n A := by
  let t : Amount M := ⟨m,nat822.mpr a⟩
  obtain ⟨n,i,v⟩ := h.first_split b w a (charge t) (charge_bound t).1 (charge_bound t).2 u
  obtain ⟨D,A,_,s,e,r,_⟩ := v.2.2.1
  exact ⟨n,A,_,i,D,price_at t,v,s,e,r⟩

theorem RepresentativeLaw.chosen_bounds (h : RepresentativeLaw Q p W ρ)
    (u : WordIndex L g) (a : Amount M) (e : ChosenBlock g ρ a.val n A) :
    ∃ B x y, IU845.Diff (power ωₘ) A B ∧ OpenBits ωₘ A ∧ OpenBits ωₘ B ∧
      edge ρ A x ∧ edge ρ B y ∧ code (half M) ∈ₘ x ∧
      ¬code (half M+charge a) ∈ₘ x ∧ ¬code (half M) ∈ₘ y := by
  obtain ⟨z,i,D,l,k,t,j,r⟩ := e
  have eq := l.unique (price_at a)
  subst z
  obtain ⟨_,E,X,B,x,y,s,v,o,h'⟩ := h.first_split_bounds k
  obtain rfl := u.decode k.1.1 (fun _ d => power_spec.mpr (t _ d)) s j v
  obtain rfl := r.unique o
  exact ⟨B,x,y,h'⟩

def Pick (C m n A : M) := ∃ z, IsOP n A z ∧ edge C m z

set_option maxHeartbeats 8000000 in
theorem RepresentativeLaw.schedule (h : RepresentativeLaw Q p W ρ) (b : QuotientProjection Q p)
    (w : Nonprincipal Q W) (u : WordIndex L g) :
    ∃ C, ∀ m n A, Pick C m n A ↔ m ∈ₘ ωₘ ∧ ChosenBlock g ρ m n A := by
  let P (m z : M) := ∃ n A, IsOP n A z ∧ ChosenBlock g ρ m n A
  obtain ⟨C,_,e⟩ := graph_of (a:=ωₘ) (b:=prod ωₘ (power (power ωₘ))) P
    (by iu884_formula) (by
      intro m a
      obtain ⟨n,A,l⟩ := h.chosen b w u a
      exact ⟨op n A,op_mem.mpr ⟨l.info.1,power_spec.mpr l.info.2.2.1.1⟩,n,A,op_spec.mpr rfl,l⟩)
    (by
      rintro m _ z y ⟨_,_,e,k⟩ ⟨_,_,r,l⟩
      obtain ⟨rfl,rfl⟩ := k.unique u l
      exact (op_spec.mp e).trans (op_spec.mp r).symm)
  refine ⟨C,fun m n A => ⟨?_,fun j =>
    ⟨_,op_spec.mpr rfl,(e _ _).mpr ⟨j.1,n,A,op_spec.mpr rfl,j.2⟩⟩⟩⟩
  rintro ⟨z,d,x⟩
  obtain ⟨a,_,_,r,l⟩ := (e _ _).mp x
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp d).symm.trans (op_spec.mp r))
  exact ⟨a,l⟩
end
end InvariantsUniversality.Internal884.Q885
