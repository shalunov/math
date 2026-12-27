import IU885BlockSplit

/-! Least internal codes. One injection of the class of the empty
tape numbers all finite words and then all finite sets of words.
Minimization is by foundation on actual subsets of the original omega. -/
namespace InvariantsUniversality.Internal884.Q885
open ZF InvariantsUniversality.Internal884.Bind Transfer
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {Q W p ρ m n x y A B U v t D E r g L l u i j : M}

def WordIndex (L g : M) := EClass ∅ₘ L ∧ Injection g L ωₘ
def ListNumber (g D i : M) := ∃ z, Image g D z ∧ edge g z i

theorem word_index (M : Type u) [lang.Structure M] [ZF M] : ∃ L g : M, WordIndex L g := by
  obtain ⟨L,h⟩ := eclass_exists (∅ₘ : M)
  obtain ⟨g,t⟩ := countable_class (show Target L from ⟨∅ₘ,empty_sub _,h⟩)
  exact ⟨L,g,h,t⟩

theorem WordIndex.initial (h : WordIndex L g) (k : n ∈ₘ ωₘ) : Sub (power n) L := by
  intro x t
  have p := power_spec.mp t
  exact (h.1 _).mpr ⟨sub_trans p (nat_sub _ k),n,k,fun i _ a =>
    iff_of_false (zero _) (fun b => a (p i b))⟩

theorem WordIndex.number (h : WordIndex L g) (k : n ∈ₘ ωₘ) (s : Sub D (power n)) :
    ∃ i, i ∈ₘ ωₘ ∧ ListNumber g D i := by
  have t := sub_trans s (h.initial k)
  obtain ⟨z,zt,u⟩ := h.2.image t
  obtain ⟨f,j⟩ := h.2.restrict t u
  have p : KFin z := by
    refine (Column.k_subset (k_nat _ k).power s).image j.1 (fun x => ⟨fun a => ?_,?_⟩)
    · obtain ⟨y,e⟩ := j.2.2 _ a
      exact ⟨y,(j.1.val e).1,e⟩
    · exact fun ⟨_,_,e⟩ => (j.1.val e).2
  obtain ⟨b,hb,c⟩ := Column.bounded_kfin p zt
  obtain ⟨i,e⟩ := h.2.1.2.1 z (h.initial hb _ (power_spec.mpr c))
  exact ⟨i,(h.2.1.val e).2,z,u,e⟩

theorem WordIndex.decode (h : WordIndex L g) (k : n ∈ₘ ωₘ)
    (s : Sub D (power n)) (t : Sub E (power n)) (a : ListNumber g D i)
    (b : ListNumber g E i) : D = E := by
  obtain ⟨x,f,r⟩ := a
  obtain ⟨y,j,v⟩ := b
  obtain rfl := h.2.2 _ _ _ r v
  exact h.2.image_injective (sub_trans s (h.initial k)) (sub_trans t (h.initial k)) f j

def Least (P : M → Prop) (i : M) := i ∈ₘ ωₘ ∧ P i ∧ ∀ j, j ∈ₘ i → ¬P j

theorem least_index (P : M → Prop) (d : FO (fun e : Unit → M => P (e ())))
    (a : ∃ i, i ∈ₘ ωₘ ∧ P i) : ∃ i, Least P i := by
  obtain ⟨V,u⟩ := separation ωₘ P d
  obtain ⟨x,t⟩ := a
  obtain ⟨i,j,k⟩ := foundation V (fun b => zero x (b ▸ ((u x).mpr t)))
  obtain ⟨v,y⟩ := (u i).mp j
  exact ⟨i,v,y,fun r e q => k r e ((u _).mpr ⟨nat_sub _ v _ e,q⟩)⟩

theorem Least.unique {P : M → Prop} (a : Least P i) (b : Least P j) : i = j := by
  rcases nat_compare _ a.1 _ b.1 with v|v|v
  · exact (b.2.2 _ v a.2.1).elim
  · exact v
  · exact (a.2.2 _ v b.2.1).elim

def Admissible (g ρ m l u n i : M) := ∃ D A v, (∀ r, r ∈ₘ D → Sub r n) ∧ ListNumber g D i ∧
  Span m n D A ∧ edge ρ A v ∧ l ∈ₘ v ∧ ¬u ∈ₘ v

def LengthAt (g ρ m l u n : M) := m ∈ₘ n ∧ ∃ i, i ∈ₘ ωₘ ∧ Admissible g ρ m l u n i
def FirstSplit (g ρ m l u n i : M) :=
  Least (LengthAt g ρ m l u) n ∧ Least (Admissible g ρ m l u n) i

theorem FirstSplit.unique {n' : M} (a : FirstSplit g ρ m l u n i) (b : FirstSplit g ρ m l u n' j) :
    n = n' ∧ i = j := by
  obtain rfl := a.1.unique b.1
  exact ⟨rfl,a.2.unique b.2⟩

set_option maxHeartbeats 4000000 in
theorem RepresentativeLaw.first_split (h : RepresentativeLaw Q p W ρ) (j : QuotientProjection Q p)
    (w : Nonprincipal Q W) (a : m ∈ₘ ωₘ) (s : Price M) (z : 0 < s) (l : s < 1)
    (k : WordIndex L g) : ∃ n i, FirstSplit g ρ m (code (half M)) (code (half M+s)) n i := by
  obtain ⟨n,t,b,D,A,v,p',r,d,o,x⟩ := h.block_half j w a s z l
  obtain ⟨i,f,y⟩ := k.number t p'
  obtain ⟨n',e⟩ := least_index (LengthAt g ρ m (code (half M)) (code (half M+s)))
    (by iu884_formula) ⟨n,t,b,i,f,D,A,v,fun _ t' => power_spec.mp (p' _ t'),y,r,d,o,x⟩
  obtain ⟨j',e'⟩ := least_index (Admissible g ρ m (code (half M)) (code (half M+s)) n')
    (by iu884_formula) e.2.1.2
  exact ⟨n',j',e,e'⟩

theorem RepresentativeLaw.first_split_bounds (h : RepresentativeLaw Q p W ρ) {s : Price M}
    (a : FirstSplit g ρ m (code (half M)) (code (half M+s)) n i) :
    m ∈ₘ n ∧ ∃ D A B x y, Sub D (power n) ∧ ListNumber g D i ∧ Span m n D A ∧
      IU845.Diff (power ωₘ) A B ∧ OpenBits ωₘ A ∧ OpenBits ωₘ B ∧
      edge ρ A x ∧ edge ρ B y ∧ code (half M) ∈ₘ x ∧
      ¬code (half M+s) ∈ₘ x ∧ ¬code (half M) ∈ₘ y := by
  obtain ⟨D,A,x,t,j,r,d,l,k⟩ := a.2.2.1
  have m' := a.1.1
  have Z := IU851.Join.host (model M)
  obtain ⟨B,b⟩ := Z.hasDiff (power ωₘ) A
  have o := r.is_open m'
  have u : OpenBits ωₘ B := by
    refine ⟨fun _ e => ((b _).mp e).1,fun y e =>
      ⟨n,cap y n,nat_sub _ m',Column.ordinal_finite m',mem_cap _ _,fun z hz f => ?_⟩⟩
    apply (b _).mpr
    refine ⟨power_spec.mpr hz,fun q => ((b _).mp e).2 ?_⟩
    obtain ⟨_,w,w',g'⟩ := (r _).mp q
    exact (r _).mpr ⟨power_spec.mp ((b _).mp e).1,w,w',fun i h' t' =>
      (g' i h' t').trans ((and_iff_left h').symm.trans
        (((f i).symm.trans (mem_cap _ _ i)).trans (and_iff_left h')))⟩
  obtain ⟨y,c⟩ := h.law.1.get (open_borel u)
  refine ⟨a.1.2.1.1,D,A,B,x,y,fun _ z' => power_spec.mpr (t _ z'),j,r,b,o,u,d,c,l,k,fun e => ?_⟩
  have dis : IU845.Disjoint A B := fun i h' t' => ((b _).mp t').2 h'
  have eq : IU845.Union A B (power ωₘ) := by
    intro z
    rw [b]
    exact ⟨fun h' => (Classical.em (IU845.E z A)).imp_right (fun v' => ⟨h',v'⟩),
      fun e' => e'.elim (o.1 z) And.left⟩
  exact not_lt_of_ge (two_halves M) (disjoint_bound
    (h.law.2.2.1 _ _ _ _ _ _ dis eq d c h.2.1) l e)
end InvariantsUniversality.Internal884.Q885
