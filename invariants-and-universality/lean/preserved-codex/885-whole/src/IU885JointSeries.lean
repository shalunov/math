import IU885Ledger

/-! Iterate the least admissible choice with the original recursion,
charge, and continuous quotient-lift construction. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

variable {Q p W ρ L g m n A B C U V S F R i : M}

def Trial (C g m n B : M) := ∃ U, First C g m n U ∧ Span m n U B

theorem Trial.unique {n' : M} (r : Ledger ρ C) (u : WordIndex L g)
    (e : Trial C g m n A) (f : Trial C g m n' B) : n = n' ∧ A = B := by
  obtain ⟨_,a,t⟩ := e
  obtain ⟨_,b,y⟩ := f
  obtain ⟨rfl,rfl⟩ := a.unique r u b
  exact ⟨rfl,t.unique y⟩

theorem Trial.info (r : Ledger ρ C) (e : Trial C g m n B) :
    n ∈ₘ ωₘ ∧ m ∈ₘ n ∧ OpenBits ωₘ B ∧ ∃ U, Span m n U B := by
  obtain ⟨U,k,t⟩ := e
  exact ⟨k.1.1,((r _ _ _).mp k.2.1).2.2.1,t.is_open k.1.1,U,t⟩

theorem trial (h : RepresentativeLaw Q p W ρ) (q : QuotientProjection Q p)
    (w : Nonprincipal Q W) (u : WordIndex L g) (r : Ledger ρ C) (k : m ∈ₘ ωₘ) :
    ∃ n B, Trial C g m n B := by
  obtain ⟨n,U,e⟩ := first h q w k u r
  obtain ⟨B,t⟩ := make_span m n U
  exact ⟨n,B,U,e,t⟩

def JointSeries (C g F R : M) :=
  MapOn F ωₘ ωₘ ∧ edge F ∅ₘ ∅ₘ ∧ BlockSequence R ∧
  ∀ i B, edge R i B → ∃ m n, edge F i m ∧ edge F (succ i) n ∧
    Sub i m ∧ m ∈ₘ n ∧ Trial C g m n B

theorem series (h : RepresentativeLaw Q p W ρ) (q : QuotientProjection Q p)
    (w : Nonprincipal Q W) (u : WordIndex L g) (r : Ledger ρ C) :
    ∃ F R, JointSeries C g F R := by
  obtain ⟨S,t,v⟩ := graph_of (a:=ωₘ) (b:=ωₘ) (fun m n => ∃ B, Trial C g m n B)
    (by iu884_formula)
    (by
      intro m k
      obtain ⟨n,B,e⟩ := trial h q w u r k
      exact ⟨n,(e.info r).1,B,e⟩)
    (by
      rintro m _ n n' ⟨_,e⟩ ⟨_,f⟩
      exact (e.unique r u f).1)
  have inc (m n : M) (a : edge S m n) : m ∈ₘ n := by
    obtain ⟨_,_,e⟩ := (v _ _).mp a
    exact (e.info r).2.1
  obtain ⟨F,d⟩ := iter_exists zero_nat t
  obtain ⟨R,f,b⟩ := graph_of (a:=ωₘ) (b:=power (power ωₘ))
    (fun i B => ∃ m n, edge F i m ∧ Trial C g m n B) (by iu884_formula) (by
      intro i k
      obtain ⟨m,j⟩ := d.1.2.1 i k
      obtain ⟨n,B,e⟩ := trial h q w u r (d.1.val j).2
      exact ⟨B,power_spec.mpr (e.info r).2.2.1.1,m,n,j,e⟩)
    (by
      rintro i _ A B ⟨_,_,j,e⟩ ⟨_,_,l,g'⟩
      obtain rfl := d.1.2.2 _ _ _ j l
      exact (e.unique r u g').2)
  refine ⟨F,R,d.1,d.2.1,⟨f,?_⟩,?_⟩
  · intro i B e
    obtain ⟨_,m,n,j,l⟩ := (b _ _).mp e
    obtain ⟨k,_,_,U,z⟩ := l.info r
    exact ⟨m,n,U,iter_lower t inc d j,k,z⟩
  intro i B e
  obtain ⟨k,m,n,j,l⟩ := (b _ _).mp e
  have a := (v _ _).mpr ⟨(d.1.val j).2,B,l⟩
  exact ⟨m,n,j,d.next k j a,iter_lower t inc d j,inc _ _ a,l⟩

def Side (B : M) (bit : Prop) (y : M) :=
  (bit ∧ y = B) ∨ (¬bit ∧ IU845.Diff (power ωₘ) B y)

theorem Trial.bound (r : Ledger ρ C)
    {a : Amount M} (e : Trial C g a.val n B) (d : Prefix a.val A)
    {x y Z Y : M} {bit : Prop} (k : Side B bit Z) (l : Restricts A Z Y)
    (v : edge ρ A x) (t : edge ρ Y y) (h : RepresentativeLaw Q p W ρ) :
    Capped (charge a).b.val x y := by
  obtain ⟨U,f,g'⟩ := e
  obtain ⟨_,kn,_,I,H,b,u,J,V,o,s,c,z⟩ := (r _ _ _).mp f.2.1
  obtain rfl := u.unique (rate a)
  obtain ⟨D,w⟩ := make_span a.val n V
  have comp := complementary o s c g' w
  rcases k with ⟨_,rfl⟩|⟨_,k⟩
  · obtain ⟨v',e'⟩ := mass (m:=a.val) h kn v V
    exact (z _ ((b _).mpr d) _ _ _ v ⟨_,_,g',l,t⟩ e').1
  · obtain rfl : Z = D := ZF.ext fun i => (k i).trans (comp i).symm
    obtain ⟨v',e'⟩ := mass (m:=a.val) h kn v U
    exact (z _ ((b _).mpr d) _ _ _ v e' ⟨_,_,w,l,t⟩).2

