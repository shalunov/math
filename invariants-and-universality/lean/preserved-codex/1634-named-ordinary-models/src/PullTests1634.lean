import PanelConflict1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}
variable (B : Ground M l) {a b c t i j x y z w q d e r p f g u J F X A D S O H K Y : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

variable {T U : GPanel C}

variable {N L Z : ZFSet.{u}}
def Pulled (M D X F L : ZFSet.{u}) :=
  relation D X (fun x z => ∃ y ∈ M, pair x y ∈ F ∧ pair y z ∈ L)

include B in
theorem pulled_in (dm : D ∈ M) (xm : X ∈ M) (fm : F ∈ M) (lm : L ∈ M) :
    Pulled M D X F L ∈ M := B.rel dm xm (by internal_def)

theorem pulled_get (k : IsFunc D Y F) (f : pair p y ∈ F)
    (n : pair p z ∈ Pulled M D X F L) : pair y z ∈ L := by
  obtain ⟨_,_,_,_,u,t⟩ := rel_mem.mp n
  rwa [func_single k f u]

theorem BoundedRows.pull (k : IsFunc D Y F) (h : BoundedRows M K Y X L) :
    BoundedRows M K D X (Pulled M D X F L) := by
  intro x i
  obtain ⟨y,m,_⟩ := k.2 x i
  obtain ⟨A,a,t,u,f⟩ := h y (pair_mem_prod.mp (k.1 m)).2
  exact ⟨_,a,t,u,fun _ i j => f _ i (pulled_get k m j)⟩

include B in
theorem Dispute.pull (k : IsFunc D Y F) (fm : F ∈ M) (u : pair p x ∈ F) (w : pair q y ∈ F)
    (h : Dispute X L N x y) : Dispute X (Pulled M D X F L) (Pulled M D X F N) p q := by
  obtain ⟨z,m,l,n⟩ := h
  exact ⟨z,m,rel_mem.mpr ⟨(pair_mem_prod.mp (k.1 u)).1,m,_,(B.unpair (B.transitive fm u)).2,u,l⟩,
    rel_mem.mpr ⟨(pair_mem_prod.mp (k.1 w)).1,m,_,(B.unpair (B.transitive fm w)).2,w,n⟩⟩

include B in
theorem Tests.pull (k : IsFunc D Y F) (dm : D ∈ M) (fm : F ∈ M) (h : Tests M a Y X L N) :
    Tests M a D X (Pulled M D X F L) (Pulled M D X F N) := by
  refine ⟨h.cells,pulled_in B dm h.cells.1 fm h.bans,pulled_in B dm h.cells.1 fm h.signs,
    h.large.pull k,h.small.pull k,?_⟩
  intro p i z j l n
  obtain ⟨y,m,_⟩ := k.2 p i
  exact h.safe y (pair_mem_prod.mp (k.1 m)).2 _ j (pulled_get k m l) (pulled_get k m n)

include B in
theorem shadow_map (dm : D ∈ M) (h : PanelFamily C D) :
    ∃ F ∈ M, IsFunc D P.full.carrier F ∧ ∀ T : GPanel C, T.code ∈ D →
      pair T.code (pair ∅ T.base) ∈ F := by
  let F := relation D P.full.carrier (Shadow M)
  have z := B.transitive B.bits zero_digit
  have fm : F ∈ M := B.rel dm P.full.carrier_mem (by simp only [Shadow,Part]; internal_def)
  have f (T : GPanel C) (i : T.code ∈ D) : pair T.code (pair ∅ T.base) ∈ F :=
    rel_mem.mpr ⟨i,T.form.mem,T.view.shadow B⟩
  refine ⟨_,fm,⟨?_,?_⟩,f⟩
  · intro p i
    unfold F relation at i
    exact (mem_sep.mp i).1
  intro p i
  obtain ⟨T,rfl⟩ := h p i
  exact ⟨_,f T i,fun _ m => Shadow.unique (rel_mem.mp m).2.2 (T.view.shadow B)⟩

include B in
theorem base_map (dm : D ∈ M) (h : PanelFamily C D) :
    ∃ F ∈ M, IsFunc D P.locked.carrier F ∧ ∀ T : GPanel C, T.code ∈ D → pair T.code T.base ∈ F := by
  let F := relation D P.locked.carrier (Part M true)
  have fm : F ∈ M := B.rel dm P.locked.carrier_mem (by simp only [Part]; internal_def)
  have f (T : GPanel C) (i : T.code ∈ D) : pair T.code T.base ∈ F :=
    rel_mem.mpr ⟨i,T.view.base,_,B.space.pairing
      (B.space.pairing T.view.dom T.view.edges) T.view.entries.1,rfl⟩
  refine ⟨_,fm,⟨?_,?_⟩,f⟩
  · intro p i
    unfold F relation at i
    exact (mem_sep.mp i).1
  intro p i
  obtain ⟨T,rfl⟩ := h p i
  exact ⟨_,f T i,fun _ m => part_unique (rel_mem.mp m).2.2 (rel_mem.mp (f T i)).2.2⟩
end IU1634.Internal
