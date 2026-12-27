import IU885Fibre

/-! Exact cancellation by changing one coordinate of a sign code. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

open Walsh
variable {J K T D E S U V i j x y a b : M}

theorem half (k : KFin J) (m : i ∈ₘ J) (d : i ≠ j)
    (s : ∀ U, U ∈ₘ S ↔ U ∈ₘ power J ∧ (i ∈ₘ U ↔ j ∈ₘ U)) :
    2 * card S = card (power J) := by
  have sub : Sub S (power J) := fun _ h => ((s _).mp h).1
  obtain ⟨R,g,n,p,f⟩ := part sub
  have flip : ∀ U V, Toggle i U V → ((i ∈ₘ U ↔ j ∈ₘ U) ↔ ¬(i ∈ₘ V ↔ j ∈ₘ V)) := by
    intro U V h
    rw [h,h]
    have q := Ne.symm d
    tauto
  obtain ⟨t,l,w⟩ := graph_of (a:=S) (b:=R) (Toggle i) (by iu884_formula) (by
    intro U h
    obtain ⟨a,c⟩ := (s U).mp h
    obtain ⟨V,v,e⟩ := toggle_exists m (power_spec.mp a)
    exact ⟨V,(n _).mpr ⟨power_spec.mpr v,
      fun q => (flip _ _ e).mp c ((s _).mp q).2⟩,e⟩) (fun _ _ _ _ => toggle_unique)
  have e : Bijection t S R := by
    refine ⟨l,fun _ _ _ h h' => toggle_unique (reverse_toggle ((w _ _).mp h).2)
      (reverse_toggle ((w _ _).mp h').2),?_⟩
    intro V hv
    obtain ⟨a,c⟩ := (n _).mp hv
    obtain ⟨U,u,z⟩ := toggle_exists m (power_spec.mp a)
    have q := reverse_toggle z
    exact ⟨U,(w _ _).mpr ⟨(s _).mpr ⟨power_spec.mpr u,
      (flip _ _ q).mpr (fun r => c ((s V).mpr ⟨a,r⟩))⟩,q⟩⟩
  have kr := Column.k_subset k.power g
  have ks := Column.k_subset k.power sub
  rw [sum_card kr ks f p,← bij_card ks kr e,two_mul]

theorem same_op : Column.Same (op i a) (op j b) ↔ i = j := by
  constructor
  · rintro ⟨_,_,_,u,v⟩
    exact (op_inj (op_spec.mp u)).1.trans (op_inj (op_spec.mp v)).1.symm
  · rintro rfl
    exact ⟨_,_,_,op_spec.mpr rfl,op_spec.mpr rfl⟩

def Colored (U x : M) := ∃ i a, IsOP i a x ∧ i ∈ₘ U

theorem color_op : Colored U (op i a) ↔ i ∈ₘ U := by
  constructor
  · rintro ⟨_,_,h,l⟩
    exact (op_inj (op_spec.mp h)).1.symm ▸ l
  · exact fun u => ⟨i,a,op_spec.mpr rfl,u⟩

def Aligned (J T E : M) :=
  Sub E (prod (power J) (prod T T)) ∧
  ∀ U x y, edge E U (op x y) ↔ U ∈ₘ power J ∧ x ∈ₘ T ∧ y ∈ₘ T ∧
    (Colored U x ↔ Colored U y)

theorem aligned (J T : M) : ∃ E, Aligned J T E := by
  obtain ⟨E,s,r⟩ := relation (power J) (prod T T)
    (fun U t => ∃ x y, IsOP x y t ∧ (Colored U x ↔ Colored U y)) (by iu884_formula)
  refine ⟨E,s,fun U x y => ?_⟩
  rw [r,op_mem]
  constructor
  · rintro ⟨u,⟨a,b⟩,_,_,p,c⟩
    obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp p)
    exact ⟨u,a,b,c⟩
  · exact fun ⟨u,a,b,c⟩ => ⟨u,⟨a,b⟩,_,_,op_spec.mpr rfl,c⟩

theorem diagonal (l : KFin K) (k : KFin T) (q : Sub T (prod J K)) (u : Amount M)
    (h : ∀ i, i ∈ₘ J → ∀ S, Slice T i S → card S ≤ u) :
    ∃ D, Sub D (prod T T) ∧ (∀ x y, edge D x y ↔ x ∈ₘ T ∧ y ∈ₘ T ∧ Column.Same x y) ∧
      card D ≤ u*card T := by
  obtain ⟨D,s,r⟩ := relation T T Column.Same (by iu884_formula)
  refine ⟨D,s,r,?_⟩
  suffices l : Way ∅ₘ (1*card D) (u*card T) by simpa using l.1 rfl
  refine by_row k k s ?_
  intro x hx S e
  refine ⟨fun _ => ?_,fun g => (g rfl).elim⟩
  obtain ⟨i,a,hi,_,rfl⟩ := prod_elim (q _ hx)
  obtain ⟨V,w⟩ := slice q i
  have eq : S = prod (pair i i) V := by
    apply ZF.ext
    intro y
    rw [e,r,and_iff_right hx]
    constructor
    · rintro ⟨hy,m⟩
      obtain ⟨j,b,_,_,rfl⟩ := prod_elim (q _ hy)
      obtain rfl := same_op.mp m
      exact op_mem.mpr ⟨pair_spec.mpr (.inl rfl),(w _).mpr (edge_iff.mpr hy)⟩
    · intro hy
      obtain ⟨j,b,t,v,rfl⟩ := prod_elim hy
      obtain rfl : j = i := (pair_spec.mp t).elim id id
      exact ⟨edge_iff.mp ((w _).mp v),same_op.mpr rfl⟩
  have kv := Column.k_subset l (w.sub q)
  rw [eq,times_card (singleton i).1 kv,(singleton i).2,one_mul,one_mul]
  exact h i hi V w

