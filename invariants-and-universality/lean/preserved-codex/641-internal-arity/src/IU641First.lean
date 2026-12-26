import IU641Range
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


/-- We use two properties of a family of large sets. Its countable
intersection property is tested solely on internal sequences. -/
def CategoryBase (M : Model.{u}) (C : M.obj) :=
  (∀ U, M.mem U C → M.sub U (cantor M)) ∧
  (∀ U V, M.mem U C → M.mem V C → ∃ x, M.mem x U ∧ M.mem x V) ∧
  (∀ U V, M.mem U C → M.sub U V → M.sub V (cantor M) → M.mem V C) ∧
  ∀ s, M.mem s (space M C) → ∃ x y, M.mem x (cantor M) ∧ M.mem y (cantor M) ∧
    ¬ E0 M x y ∧ ∀ n : N M, M.mem x (read M s n.v) ∧ M.mem y (read M s n.v)

def Flat (M : Model.{u}) (L U : M.obj) (j : N M) :=
  ∀ x y, M.mem x U → M.mem y U → RawAt M L x j = RawAt M L y j

def Generic (M : Model.{u}) (C L : M.obj) (j : N M) :=
  ∃ U, M.mem U C ∧ Flat M L U j

def pool (M : Model.{u}) (C L : M.obj) (j : N M) :=
  pick M.empty fun B => ∀ x, M.mem x B ↔ M.mem x (cantor M) ∧
    ∃ U, M.mem U C ∧ Flat M L U j ∧ M.mem x U

theorem flatD {L U : Γ → M.obj} {j : Γ → N M}
    (l : V A L) (h : V A U) (n : Num A j) :
    D A (fun a => Flat M (L a) (U a) (j a)) := by
  unfold Flat RawAt coord
  repeat' first | with_reducible apply clsV | fo1

theorem poolV (C L : M.obj) {j : Γ → N M} (n : Num A j) :
    V A (fun a => pool M C L (j a)) := by
  unfold pool
  apply V.pick (V.const _)
  repeat' first | with_reducible apply flatD | fo1

theorem pool_spec (M : Model.{u}) (C L : M.obj) (j : N M) (x : M.obj) :
    M.mem x (pool M C L j) ↔ M.mem x (cantor M) ∧
      ∃ U, M.mem U C ∧ Flat M L U j ∧ M.mem x U := by
  apply pick_set
  apply sep
  repeat' first | with_reducible apply flatD | fo1

theorem pooled {C L : M.obj} (h : CategoryBase M C) {j : N M} (g : Generic M C L j) :
    M.mem (pool M C L j) C ∧ Flat M L (pool M C L j) j := by
  constructor
  · obtain ⟨U,u,f⟩ := g
    exact h.2.2.1 U _ u (fun x hx =>
      (pool_spec _ _ _ _ _).mpr ⟨h.1 U u _ hx,U,u,f,hx⟩)
      (fun x hx => ((pool_spec _ _ _ _ _).mp hx).1)
  · intro x y hx hy
    obtain ⟨_,U,u,f,e⟩ := (pool_spec _ _ _ _ _).mp hx
    obtain ⟨_,V,v,g',k⟩ := (pool_spec _ _ _ _ _).mp hy
    obtain ⟨z,a,b⟩ := h.2.1 _ _ u v
    exact (f x z e a).trans (g' z y b k)

/-- A fixed definable pool for each coordinate avoids any choice of a
sequence of generic values in the quotient. -/
theorem first_varying {C L : M.obj} (h : CategoryBase M C)
    (g : GraphOn M L (Q M) (space M (Q M)))
    (inj : ∀ x y, M.mem x (Q M) → M.mem y (Q M) → read M L x = read M L y → x = y) :
    ∃ j : N M, ¬ Generic M C L j ∧
      ∀ k, k < j → M.mem (pool M C L k) C ∧ Flat M L (pool M C L k) k := by
  have ex : ∃ j, ¬ Generic M C L j := by
    apply Classical.byContradiction
    intro no
    have all (k : N M) := pooled h (L:=L) (j:=k)
      (Classical.byContradiction (fun hn => no ⟨k,hn⟩))
    obtain ⟨s,hs⟩ := seq_exists (x:=pool M C L) (poolV C L (Num.norm (V.root M)))
    have sm : M.mem s (space M C) := by
      apply (space_spec M _ _).mpr
      exact ⟨fun z => (hs z).trans (by simp only [seq_read hs]),fun i => by
        rw [seq_read hs i]; exact (all i).1⟩
    obtain ⟨x,y,hx,hy,ne,e⟩ := h.2.2.2 s sm
    have eq (n : N M) : RawAt M L x n = RawAt M L y n := by
      have a := e n
      rw [seq_read hs n] at a
      exact (all n).2 _ _ a.1 a.2
    have qx := (Q_spec M _).mpr ⟨x,hx,rfl⟩
    have qy := (Q_spec M _).mpr ⟨y,hy,rfl⟩
    apply ne
    apply (cls_eq hy).mp
    apply inj _ _ qx qy
    apply M.ext
    intro z
    rw [((space_spec M _ _).mp (g.2 _ qx)).1 z,((space_spec M _ _).mp (g.2 _ qy)).1 z]
    exact exists_congr fun n => by unfold RawAt coord at eq; simp only [eq n]
  obtain ⟨j,a,b⟩ := first_exists (p:=fun j => ¬ Generic M C L j) (by
    unfold Generic
    repeat' first | with_reducible apply flatD | fo1) ex
  exact ⟨j,a,fun k hk => pooled h (Classical.byContradiction (b k hk))⟩

/-- This is the precise obstruction to a smooth classifier. An invariant
ordered readout, generically constant on the invariant domain, contradicts
the least-coordinate test. -/
theorem classifier_obstruction {C L U lift f : M.obj} {j : N M}
    (varies : ¬ Generic M C L j)
    (h : GraphOn M lift U (cantor M))
    (eq : ∀ x, M.mem x U → cls M (read M lift x) = RawAt M L x j)
    (classifies : ∀ x y, M.mem x U → M.mem y U →
      (read M f x = read M f y ↔ E0 M (read M lift x) (read M lift y))) :
    (∀ x y, M.mem x U → M.mem y U → E0 M x y → read M f x = read M f y) ∧
    ¬ ∃ V, M.mem V C ∧ M.sub V U ∧ ∀ x y, M.mem x V → M.mem y V → read M f x = read M f y := by
  have prop (x y) (hx : M.mem x U) (hy : M.mem y U) :
      read M f x = read M f y ↔ RawAt M L x j = RawAt M L y j := by
    rw [classifies _ _ hx hy,← cls_eq (h.2 y hy),eq _ hx,eq _ hy]
  constructor
  · intro x y hx hy e
    apply (prop _ _ hx hy).mpr
    unfold RawAt
    apply congrArg (fun z => coord M L z j)
    apply M.ext
    intro a
    rw [cls_spec,cls_spec]
    exact and_congr_right fun _ => ⟨E0_trans (E0_symm e),E0_trans e⟩
  · rintro ⟨V,hv,s,c⟩
    exact varies ⟨V,hv,fun x y hx hy => (prop _ _ (s x hx) (s y hy)).mp (c x y hx hy)⟩

end IU641.FO
