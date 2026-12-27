import InnerAleph16410

/-! Restricting assignment spaces in the public cylinder algebra.

The two assignment spaces need not contain one another. The comparison
predicate remembers a common bound in the model's own omega, so that it
applies to every element of the least algebra, even in nonstandard models. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
namespace IU16410.Construct
open ZFCModel Stage
variable {M : ZFCModel.{0}} {A S T s t x y u v R : M.obj}

def Adequate (M : ZFCModel.{0}) (A S : M.obj) : Prop :=
  M.sub S (seq M A) ∧
  (∀ x, M.mem x A → ∃ s, M.mem s S ∧ M.ev s M.empty = x) ∧
  ∀ s, M.mem s S → ∀ x, M.mem x A → ∃ t, M.mem t S ∧ shift M s t ∧ M.ev t M.empty = x

theorem full_adequate (M : ZFCModel.{0}) (A : M.obj) : Adequate M A (seq M A) := by
  refine ⟨fun _ h => h,fun _ h => simple h,?_⟩
  intro s hs x hx
  obtain ⟨t,m,e,w⟩ := extend_seq hs hx
  exact ⟨t,m,w,e⟩

namespace Thin
def Same (M : ZFCModel.{0}) (n : M.N) (s t : M.obj) :=
  ∀ i : M.N, i ≤ n → M.ev s i.val = M.ev t i.val

variable {m n : M.N}

theorem Same.symm (h : Same M n s t) : Same M n t s :=
  fun i p => (h i p).symm

theorem Same.mono (h : Same M n s t) (e : m ≤ n) : Same M m s t :=
  fun i p => h i (le_trans p e)

theorem Same.extend (h : Same M n s t) (a : shift M s u) (b : shift M t v)
    (eq : M.ev u M.empty = M.ev v M.empty) : Same M n.next u v := by
  intro i hi
  rcases i.pred with rfl|⟨j,rfl⟩
  · exact eq
  exact (a _ j.nat).trans ((h j (N.lt_next_iff.mp (N.next_le_iff.mp hi))).trans (b _ j.nat).symm)

theorem head_mem (a : Adequate M A S) (m : M.mem s S) : M.mem (M.ev s M.empty) A :=
  ev_mem ((seq_iff M A _).mp (a.1 _ m)) M.laws.infinity.1.1

theorem tail_exists (m : M.mem s (seq M A)) : ∃ t, M.mem t (seq M A) ∧ shift M t s := by
  obtain ⟨t,w,r⟩ := M.func M.omega A (fun i => M.ev s (M.succ i)) (by stage16410)
    (fun _ h => ev_mem ((seq_iff _ _ _).mp m) (M.laws.infinity.1.2 _ h))
  exact ⟨t,(seq_iff _ _ _).mpr w,fun i hi => (r i hi).symm⟩

theorem realize (a : Adequate M A S) (n : M.N) :
    ∀ s, M.mem s (seq M A) → ∃ t, M.mem t S ∧ Same M n s t := by
  refine N.ind (P := fun k => ∀ s, M.mem s (seq M A) → ∃ t, M.mem t S ∧ Same M k s t)
    (by unfold Same; ev16410) ?_ ?_ n
  · intro s hs
    obtain ⟨t,m,e⟩ := a.2.1 _ (head_mem (full_adequate M A) hs)
    refine ⟨t,m,fun i hi => ?_⟩
    rw [le_antisymm hi i.nonneg]
    exact e.symm
  intro j ih s hs
  obtain ⟨u,p,w⟩ := tail_exists hs
  obtain ⟨v,k,h⟩ := ih u p
  obtain ⟨t,l,q,e⟩ := a.2.2 _ k _ (head_mem (full_adequate M A) hs)
  exact ⟨t,l,h.extend w q e.symm⟩

/-- Internal induction uses separation in the power set and minimality of
the actual algebra. No external syntax enumeration is involved. -/
theorem alg_induct {P : M.obj → Prop} (d : DP (singleC M) P)
    (z : P M.empty)
    (b : ∀ (w : Bool) u v, M.mem u (terms M A) → M.mem v (terms M A) →
      P (atom M w S u v))
    (f : ∀ u v, P u → P v → P (imp M S u v))
    (g : ∀ u, P u → P (quant M S u u)) (h : M.mem R (alg M A S)) : P R := by
  obtain ⟨U,r⟩ := M.defineSet (M.power S) P d
  have ok : Good M A S U := by
    refine ⟨fun _ p => ((r _).mp p).1,?_,?_⟩
    · intro p hp
      refine (r p).mpr ⟨atoms_sub M A S p hp,?_⟩
      rcases (join_iff M _ _ _).mp hp with e|e
      · rw [(M.singleton_iff_mem _ _).mp e];exact z
      rcases (join_iff M _ _ _).mp e with t|t
      · obtain ⟨_,u,v,m,n,rfl⟩ := (image_iff (atom_bin true S) _).mp t
        exact b _ _ _ m n
      obtain ⟨_,u,v,m,n,rfl⟩ := (image_iff (atom_bin false S) _).mp t
      exact b _ _ _ m n
    intro p hp
    rcases (join_iff M _ _ _).mp hp with e|e
    · exact e
    rcases (join_iff M _ _ _).mp e with t|t
    · obtain ⟨w,u,v,m,n,rfl⟩ := (image_iff (imp_bin M S) _).mp t
      exact (r _).mpr ⟨w,f _ _ ((r _).mp m).2 ((r _).mp n).2⟩
    obtain ⟨w,u,v,m,_,rfl⟩ := (image_iff (quant_bin M S) _).mp t
    exact (r _).mpr ⟨w,g _ ((r _).mp m).2⟩
  exact ((r _).mp (((alg_iff M _ _ _).mp h).2 U ok)).2

def Linked (M : ZFCModel.{0}) (S T R U : M.obj) (n : M.N) :=
  ∀ s, M.mem s S → ∀ t, M.mem t T → Same M n s t → (M.mem s R ↔ M.mem t U)

theorem term_support (m : M.mem u (terms M A)) :
    ∃ n, ∀ s t, Same M n s t → val M s u = val M t u := by
  rcases (terms_iff M A u).mp m with ⟨i,p,rfl⟩|⟨x,p,rfl⟩
  · refine ⟨⟨i,p⟩,fun s t h => ?_⟩
    change val M s (var M i) = val M t (var M i)
    rw [val_var,val_var]
    exact h _ le_rfl
  refine ⟨0,fun s t _ => ?_⟩
  exact (val_par M s x).trans (val_par M t x).symm

theorem Linked.symm (h : Linked M S T x y n) : Linked M T S y x n :=
  fun _ i _ j u => (h _ j _ i u.symm).symm

theorem Linked.all_mp (a : Adequate M A S) (b : Adequate M A T) (h : Linked M S T x y n)
    (p : M.mem s S) (w : Same M n s t) (e : M.mem s (quant M S x x))
    (v) (q : M.mem v T) (l : shift M t v) : M.mem v y := by
  obtain ⟨u,k,c,d⟩ := a.2.2 _ p _ (head_mem b q)
  have z := (w.extend c l d).mono (le_of_lt n.lt_next)
  exact (h u k v q z).mp (((quant_iff M _ _ _ _).mp e).2 u k c)

theorem compare_alg (a : Adequate M A S) (b : Adequate M A T) (h : M.mem R (alg M A S)) :
    ∃ U, M.mem U (alg M A T) ∧ ∃ n, Linked M S T R U n := by
  refine alg_induct (P := fun r => ∃ U, M.mem U (alg M A T) ∧ ∃ n, Linked M S T r U n)
    (by unfold Linked Same;ev16410) ?_ ?_ ?_ ?_ h
  · exact ⟨_,empty_mem M A T,0,fun s _ t _ _ =>
      ⟨fun k => (M.laws.empty_spec s k).elim,fun k => (M.laws.empty_spec t k).elim⟩⟩
  · intro w u v hu hv
    obtain ⟨i,e⟩ := term_support hu
    obtain ⟨j,f⟩ := term_support hv
    refine ⟨_,atom_mem T w hu hv,max i j,fun s p t q d => ?_⟩
    rw [atom_iff,atom_iff,and_iff_right p,and_iff_right q,
      e s t (d.mono (le_max_left _ _)),f s t (d.mono (le_max_right _ _))]
  · rintro u v ⟨x,g,i,e⟩ ⟨y,j,k,f⟩
    refine ⟨_,imp_mem g j,max i k,fun s p t q d => ?_⟩
    rw [imp_iff,imp_iff,and_iff_right p,and_iff_right q,
      e s p t q (d.mono (le_max_left _ _)),f s p t q (d.mono (le_max_right _ _))]
  rintro u ⟨x,g,i,e⟩
  refine ⟨_,quant_mem g,i,fun s p t q d => ?_⟩
  exact ⟨fun c => (quant_iff M _ _ _ _).mpr ⟨q,e.all_mp a b p d c⟩,
    fun c => (quant_iff M _ _ _ _).mpr ⟨p,e.symm.all_mp b a q d.symm c⟩⟩

theorem Linked.plot_sub (b : Adequate M A T) (h : Linked M S T x y n) (k : M.mem x (alg M A S)) :
    M.sub (plot M A x) (plot M A y) := by
  intro z m
  obtain ⟨p,s,q,e,r⟩ := (plot_iff M _ _ _).mp m
  obtain ⟨t,w,d⟩ := realize b n s q
  have sx := (M.laws.power_spec _ _).mp ((alg_iff M _ _ _).mp k).1 _ r
  exact (plot_iff M _ _ _).mpr ⟨p,t,b.1 _ w,(d 0 (N.nonneg _)).symm.trans e,
    (h _ sx _ w d).mp r⟩

theorem compare_plot (a : Adequate M A S) (b : Adequate M A T) (h : M.mem R (alg M A S)) :
    ∃ U, M.mem U (alg M A T) ∧ plot M A R = plot M A U := by
  obtain ⟨U,k,n,e⟩ := compare_alg a b h
  exact ⟨U,k,M.laws.ext _ _ (fun z => ⟨e.plot_sub b h z,e.symm.plot_sub a k z⟩)⟩

end Thin

/-- The actual successor operation can be read on any adequate family
of assignments, without a power-set or sequence-space absoluteness premise. -/
theorem thin_next (h : Adequate M A S) :
    M.mem x (nextLevel M A) ↔ ∃ R, M.mem R (alg M A S) ∧ x = plot M A R := by
  constructor
  · intro w
    obtain ⟨_,_,_,r,_,e⟩ := (image_iff (plot_bin M A) _).mp w
    obtain ⟨U,m,g⟩ := Thin.compare_plot (full_adequate M A) h r
    exact ⟨U,m,e.trans g⟩
  rintro ⟨R,r,rfl⟩
  obtain ⟨U,m,g⟩ := Thin.compare_plot h (full_adequate M A) r
  rw [g]
  exact plot_mem m

end IU16410.Construct
