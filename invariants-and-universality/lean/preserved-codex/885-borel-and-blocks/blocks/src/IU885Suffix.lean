import IU885Tail

/-! Shrinking probabilities for remote cylinders. We work directly with
the representing graph, excising one null hull from the sequence. -/
namespace InvariantsUniversality.Internal884.Q885
open ZF InvariantsUniversality.Internal884.Bind Transfer
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {Q W p ρ m n x y A B U v t : M}

def BlockAt (m n x A : M) := ∀ y, y ∈ₘ A ↔ Tape y ∧
  ∀ i, i ∈ₘ n → ¬i ∈ₘ m → (i ∈ₘ x ↔ i ∈ₘ y)

theorem block_at (m n x : M) : ∃ A, BlockAt m n x A := by
  obtain ⟨A,k⟩ := separation (power ωₘ)
    (fun y => ∀ i, i ∈ₘ n → ¬i ∈ₘ m → (i ∈ₘ x ↔ i ∈ₘ y)) (by iu884_formula)
  exact ⟨A,fun i => (k _).trans (and_congr power_spec Iff.rfl)⟩

theorem BlockAt.borel (a : BlockAt m n x A) (k : n ∈ₘ ωₘ) :
    IU845.Borel ωₘ (power ωₘ) A := by
  apply open_borel
  refine ⟨fun y h => power_spec.mpr ((a y).mp h).1,fun y h =>
    ⟨n,cap y n,nat_sub _ k,Column.ordinal_finite k,mem_cap _ _,?_⟩⟩
  intro z hz l
  refine (a z).mpr ⟨hz,fun i j b => (((a y).mp h).2 i j b).trans ?_⟩
  exact (and_iff_left j).symm.trans (((mem_cap _ _ i).symm.trans (l i)).trans (and_iff_left j))

theorem BlockAt.unique (a : BlockAt m n x A) (b : BlockAt m n x B) : A = B :=
  ZF.ext fun y => (a y).trans (b y).symm

theorem BlockAt.shrink {j : M} (a : BlockAt m n x A) (b : BlockAt m j x B) (s : Sub n j) :
    Sub B A := by
  intro y t
  obtain ⟨u,v⟩ := (b y).mp t
  exact (a y).mpr ⟨u,fun i e => v i (s i e)⟩

theorem BlockAt.move (a : BlockAt m n x A) (b : Agree n x y) : BlockAt m n y A := by
  intro z
  refine (a z).trans (and_congr_right fun _ => ⟨fun h i k e => ?_,fun h i k e => ?_⟩)
  · exact (b i k).symm.trans (h i k e)
  · exact (b i k).trans (h i k e)

def PositiveTest (t : M) := IU845.Frac ωₘ t ∧ ∃ a b, IU845.OP a b t ∧ ¬IU845.EmptySet a
def Heavy (ρ t m n x : M) := ∃ A v, BlockAt m n x A ∧ edge ρ A v ∧ t ∈ₘ v

theorem RepresentativeLaw.trim (h : RepresentativeLaw Q p W ρ) (a : edge ρ A v)
    (b : edge ρ B ∅ₘ) (d : IU845.Diff A B U) : edge ρ U v := by
  have Z := IU851.Join.host (model M)
  have o := IU851.Join.sameOmega (model M)
  have l := h.law
  have j := IU845.Borel.diff o (l.1.pair a).1 (l.1.pair b).1 Z d
  obtain ⟨S,k⟩ := Z.hasDiff A U
  obtain ⟨y,s⟩ := l.1.get (IU845.Borel.diff o (l.1.pair a).1 j Z k)
  have u : IU845.Sub S B := by
    intro x e
    obtain ⟨x',n⟩ := (k _).mp e
    exact Classical.byContradiction (fun q => n ((d _).mpr ⟨x',q⟩))
  have y0 : y = ∅ₘ := IU845.null_sub_borel Z o zero l s b u
  subst y
  obtain ⟨w,m⟩ := l.1.get j
  have n : IU845.Disjoint U S := fun x e q => ((k x).mp q).2 e
  have r : IU845.Union U S A := fun x => by
    rw [k]
    exact ⟨fun e => (Classical.em (IU845.E x U)).imp_right fun y => ⟨e,y⟩,
      fun e => e.elim (fun y => ((d x).mp y).1) And.left⟩
  have eq : w = v := by
    rcases l.2.2.1 _ _ _ _ _ _ n r m s a with ⟨z,i⟩|⟨_,i⟩|⟨_,q,_⟩
    · exact (Z.emptyEq z zero).trans i
    · exact i
    · exact (q zero).elim
  exact eq ▸ (show edge ρ U w from m)

def TrimBlock (m x B n T : M) := ∃ A, BlockAt m n x A ∧ IU845.Diff A B T

theorem RepresentativeLaw.trims (h : RepresentativeLaw Q p W ρ) (b : edge ρ B ∅ₘ) (m x : M) :
    ∃ F, IU845.Graph F (fun i => i ∈ₘ ωₘ) (IU845.Borel ωₘ (power ωₘ)) ∧
      ∀ i A, edge F i A → TrimBlock m x B i A := by
  obtain ⟨E,r⟩ := event_set M
  have Z := IU851.Join.host (model M)
  have o := IU851.Join.sameOmega (model M)
  obtain ⟨F,j,k⟩ := graph_of (a:=ωₘ) (b:=E) (TrimBlock m x B) (by iu884_formula)
    (by
      intro i hi
      obtain ⟨A,a⟩ := block_at m i x
      obtain ⟨U,u⟩ := Z.hasDiff A B
      exact ⟨U,(r _).mpr (IU845.Borel.diff o (a.borel hi) (h.law.1.pair b).1 Z u),A,a,u⟩)
    (by
      rintro i _ U V ⟨A,a,d⟩ ⟨C,c,e⟩
      obtain rfl := a.unique c
      exact ZF.ext (fun y => (d y).trans (e y).symm))
  refine ⟨F,⟨?_,(graph845 j).2⟩,fun i A e => ((k i A).mp e).2⟩
  intro z pz
  obtain ⟨i,A,l,t,u⟩ := j.1 _ pz
  exact ⟨i,A,l,(r A).mp t,u⟩

theorem RepresentativeLaw.small_at (h : RepresentativeLaw Q p W ρ) (j : QuotientProjection Q p)
    (w : Nonprincipal Q W) (u : Tape x) (a : m ∈ₘ ωₘ) (k : PositiveTest t) :
    ∃ i, i ∈ₘ ωₘ ∧ ¬ Heavy ρ t m i x := by
  obtain ⟨B,_,b,l⟩ := h.null_suffix j w u a
  obtain ⟨F,g,r⟩ := h.trims b m x
  have d : IU845.Decreasing F := by
    intro i n S T e y z
    obtain ⟨A,i',s⟩ := r _ _ y
    obtain ⟨C,n',v⟩ := r _ _ z
    have sub := nat_trans _ (g.pair z).1 _ e
    intro q t'
    obtain ⟨q',q''⟩ := (v _).mp t'
    exact (s _).mpr ⟨i'.shrink n' sub q q',q''⟩
  have e : IU845.Vanishes F := by
    intro y
    by_contra k'
    have f (i : M) (hi : i ∈ₘ ωₘ) : Tape y ∧ ¬y ∈ₘ B ∧
        ∀ a, a ∈ₘ i → ¬a ∈ₘ m → (a ∈ₘ x ↔ a ∈ₘ y) := by
      obtain ⟨U,s⟩ := g.get hi
      obtain ⟨A,p',d'⟩ := r _ _ s
      have t' := (d' y).mp (Classical.byContradiction (fun n => k' ⟨i,U,s,n⟩))
      have v := (p' y).mp t'.1
      exact ⟨v.1,t'.2,v.2⟩
    have m' := f ∅ₘ zero_nat
    exact m'.2.1 (l y m'.1 (fun i hi => (f _ (next_nat hi)).2.2 _ (successor_mem i)))
  obtain ⟨i,U,v,s,q,n⟩ := h.law.2.2.2 F g d e t k.1 k.2
  refine ⟨i,(g.pair s).1,?_⟩
  rintro ⟨A,z,b',e',m'⟩
  obtain ⟨C,c,l'⟩ := r _ _ s
  obtain rfl := b'.unique c
  exact n (h.law.1.uniq (h.trim e' b l') q ▸ m')
end InvariantsUniversality.Internal884.Q885
