import IU885Rounding
/-! Internal table of copies of intersections with the atoms on a remote interval. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

variable {Q p W ρ A B S J T D x y v m n j d R I : M}

def Alphabet (m n J : M) := ∀ j, j ∈ₘ J ↔ ∀ i, i ∈ₘ j → i ∈ₘ n ∧ ¬i ∈ₘ m

theorem alphabet (m n : M) : ∃ J, Alphabet m n J := by
  obtain ⟨B,b⟩ := separation n (fun i => ¬ i ∈ₘ m) (by iu884_formula)
  exact ⟨power B,fun j => power_spec.trans
    ⟨fun h i u => (b _).mp (h i u),fun h i u => (b _).mpr (h i u)⟩⟩

theorem Alphabet.sub (a : Alphabet m n J) : Sub J (power n) :=
  fun _ u => power_spec.mpr (fun _ i => ((a _).mp u _ i).1)

theorem Alphabet.unique (a : Alphabet m n J) (u : x ∈ₘ J) (v : y ∈ₘ J)
    (e : ∀ i, i ∈ₘ n → ¬i ∈ₘ m → (i ∈ₘ x ↔ i ∈ₘ y)) : x = y := by
  apply ZF.ext
  intro i
  constructor
  · exact fun h => (e i ((a _).mp u i h).1 ((a _).mp u i h).2).mp h
  · exact fun h => (e i ((a _).mp v i h).1 ((a _).mp v i h).2).mpr h

theorem Alphabet.full (a : Alphabet m n J) : Span m n J (power ωₘ) := by
  intro x
  refine ⟨fun h => ?_,fun h => power_spec.mpr h.1⟩
  obtain ⟨r,b⟩ := separation x (fun i => i ∈ₘ n ∧ ¬ i ∈ₘ m) (by iu884_formula)
  exact ⟨power_spec.mp h,r,(a _).mpr (fun _ u => ((b _).mp u).2),
    fun i hi l => (b i).trans (and_iff_left ⟨hi,l⟩)⟩

theorem inter_borel (a : IU845.Borel ωₘ (power ωₘ) A)
    (b : IU845.Borel ωₘ (power ωₘ) B) (r : Restricts A B S) :
    IU845.Borel ωₘ (power ωₘ) S := by
  have Z := IU851.Join.host (model M)
  have w := IU851.Join.sameOmega (model M)
  obtain ⟨C,c⟩ := Z.hasDiff A B
  refine IU845.Borel.diff w a (IU845.Borel.diff w a b Z c) Z ?_
  intro x
  change x ∈ₘ S ↔ x ∈ₘ A ∧ ¬ IU845.E x C
  rw [r,c]
  change x ∈ₘ A ∧ x ∈ₘ B ↔ x ∈ₘ A ∧ ¬(x ∈ₘ A ∧ ¬x ∈ₘ B)
  tauto

def Weight (ρ m n A j v : M) :=
  ∃ B C, BlockAt m n j B ∧ Restricts A B C ∧ edge ρ C v

def Mass (ρ m n A D v : M) :=
  ∃ B C, Span m n D B ∧ Restricts A B C ∧ edge ρ C v

theorem weight (h : RepresentativeLaw Q p W ρ) (k : n ∈ₘ ωₘ) (i : edge ρ A x)
    (j : M) : ∃ v, Weight ρ m n A j v := by
  obtain ⟨B,b⟩ := block_at m n j
  obtain ⟨v,e⟩ := h.law.1.get (inter_borel (h.law.1.pair i).1 (b.borel k) (mem_cap _ _))
  exact ⟨v,B,_,b,mem_cap _ _,e⟩

theorem mass (h : RepresentativeLaw Q p W ρ) (k : n ∈ₘ ωₘ) (i : edge ρ A x)
    (D : M) : ∃ v, Mass ρ m n A D v := by
  obtain ⟨B,b⟩ := make_span m n D
  obtain ⟨v,e⟩ := h.law.1.get
    (inter_borel (h.law.1.pair i).1 (open_borel (b.is_open k)) (mem_cap _ _))
  exact ⟨v,B,_,b,mem_cap _ _,e⟩

theorem Weight.unique (h : RepresentativeLaw Q p W ρ)
    (a : Weight ρ m n A j x) (b : Weight ρ m n A j y) : x = y := by
  obtain ⟨B,C,r,s,u⟩ := a
  obtain ⟨B',C',r',s',u'⟩ := b
  obtain rfl := r.unique r'
  obtain rfl : C = C' := ZF.ext fun i => (s i).trans (s' i).symm
  exact h.law.1.uniq u u'

def Samples (ρ m n J d A T : M) :=
  ∀ z, z ∈ₘ T ↔ ∃ j i v, IsOP j i z ∧ j ∈ₘ J ∧ i ∈ₘ d ∧ Weight ρ m n A j v ∧ edge v i d

theorem samples (ρ m n J d A : M) : ∃ T, Samples ρ m n J d A T := by
  obtain ⟨T,r⟩ := separation (prod J d) (fun z =>
    ∃ j i v, IsOP j i z ∧ j ∈ₘ J ∧ i ∈ₘ d ∧ Weight ρ m n A j v ∧ edge v i d)
    (by iu884_formula)
  refine ⟨T,fun z => (r z).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨j,i,_,w,u,g,_⟩
  rw [op_spec.mp w]
  exact op_mem.mpr ⟨u,g⟩

theorem Samples.sub (s : Samples ρ m n J d A T) : Sub T (prod J d) := by
  intro z hz
  obtain ⟨j,i,_,w,u,g,_⟩ := (s z).mp hz
  rw [op_spec.mp w]
  exact op_mem.mpr ⟨u,g⟩

theorem Samples.tallies (h : RepresentativeLaw Q p W ρ) (s : Samples ρ m n J d A T)
    (u : j ∈ₘ J) (w : Weight ρ m n A j v) (e : Slice T j S) : Tallies v d S := by
  intro i
  rw [e,edge_iff,s]
  constructor
  · rintro ⟨a,b,t,f,_,r,c,g⟩
    obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp f)
    obtain rfl := c.unique h w
    exact ⟨r,g⟩
  · exact fun ⟨r,g⟩ => ⟨j,i,v,op_spec.mpr rfl,u,r,w,g⟩

theorem table_graph (ρ m n J d I : M) :
    ∃ R, MapOn R I (power (prod J d)) ∧
      ∀ A T, edge R A T ↔ A ∈ₘ I ∧ Samples ρ m n J d A T := by
  refine graph_of (Samples ρ m n J d) (by iu884_formula) ?_
    (fun _ _ _ _ a b => ZF.ext fun i => (a i).trans (b i).symm)
  intro A _
  obtain ⟨T,s⟩ := samples ρ m n J d A
  exact ⟨T,power_spec.mpr s.sub,s⟩

