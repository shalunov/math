import IU332Pair
open IU16410 IU823FO IU311Internal
noncomputable section
namespace IU332AD
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000

def Roots (M : Model.{u}) (f : M.obj) :=
  Injects M (XS M) f ∧ ∀ s, X M s → HC M (read M f s)
def root (M : Model.{u}) (f e s : M.obj) := read M f (read M e s)
def PairOp (M : Model.{u}) (f : M.obj) :=
  tab M (Inputs M (two M)) fun t =>
    first M (read M f (read M t M.empty)) (read M f (read M t (one M)))

variable {f e l s t u v : M.obj}
theorem pair_read (f : M.obj) : On M (Inputs M (two M)) (PairOp M f) ∧
    ∀ t, Input M (two M) t → read M (PairOp M f) t =
      first M (read M f (read M t M.empty)) (read M f (read M t (one M))) := by
  have p := tab_spec (M:=M) (f:=fun t =>
    first M (read M f (read M t M.empty)) (read M f (read M t (one M))))
    (Inputs M (two M)) (by layerfo)
  exact ⟨p.1,fun t ht => p.2 t ((mem_inputs _ _).mpr ht)⟩

theorem pair_family (r : Roots M f) :
    Family M (one M) (unary M (two M)) (unary M (PairOp M f)) M.Ordinal := by
  refine ⟨onOrd _,(unary_spec _).1,(unary_spec _).1,fun j hj => ?_⟩
  rw [(unary_spec _).2 _ hj,(unary_spec _).2 _ hj]
  refine ⟨(S (1 : N M)).ok,(pair_read _).1,fun t ht => ?_⟩
  rw [(pair_read _).2 _ ht]
  have a := ht.2.2 _ (zi M)
  have b := ht.2.2 _ (oi M)
  exact (first_spec (r.2 _ a) (r.2 _ b) (fun eq => onz M (ht.2.1 _ _ (zi M) (oi M)
    (r.1 _ _ ((memXS _ _).mpr a) ((memXS _ _).mpr b) eq)).symm)).1

def height (M : Model.{u}) (f e s t : M.obj) := first M (root M f e s) (root M f e t)
theorem atHeight (r : Roots M f) (g : Copy M e l) (hs : Xh M s) (ht : Xh M t)
    (d : s ≠ t) : First M (root M f e s) (root M f e t) (height M f e s t) := by
  have a := g.2.2.1 _ hs
  have b := g.2.2.1 _ ht
  exact first_spec (r.2 _ a) (r.2 _ b) (fun eq => d (g.2.1 _ _ ((mem_setsH _ _).mpr hs)
    ((mem_setsH _ _).mpr ht) (r.1 _ _ ((memXS _ _).mpr a) ((memXS _ _).mpr b) eq)))

theorem evalHeight (f : M.obj) (g : Copy M e l) (hs : Xh M s) (ht : Xh M t)
    (d : s ≠ t) : read M (PairOp M f) (act M e (two M) (duo M s t)) = height M f e s t := by
  rw [(pair_read _).2 _ (actInput g (duoVec hs ht) (duoInj d)),
    (act_spec _ _ _).2 _ (zi M),(act_spec _ _ _).2 _ (oi M),
    (duo_read _ _).2.1,(duo_read _ _).2.2]
  rfl

def Span (M : Model.{u}) (f e i : M.obj) :=
  ∀ s t, Xh M s → Xh M t → s ≠ t → First M (root M f e s) (root M f e t) i

theorem strictNS (d : s ≠ t) (h : M.sub s t) : ¬ M.sub t s :=
  fun k => d (M.ext s t fun x => ⟨h x,k x⟩)

theorem uniform (ad : AD M) (r : Roots M f) :
    ∃ e l i, Copy M e l ∧ Span M f e i := by
  obtain ⟨e,l,g,ord⟩ := ordinal_of_printed (printed_canonical_3_1_1 M ad) _ _ _ (pair_family r)
  have h (s t u v) (hs : Xh M s) (ht : Xh M t) (hu : Xh M u) (hv : Xh M v)
      (d : s ≠ t) (k : u ≠ v) (a : M.sub s t ↔ M.sub u v) (b : M.sub t s ↔ M.sub v u) :
      First M (root M f e s) (root M f e t) (height M f e u v) := by
    have z := ord _ (iz M) (duo M s t) (duo M u v)
    rw [(unary_spec _).2 _ (iz M),(unary_spec _).2 _ (iz M)] at z
    have eq := z (duoVec hs ht) (duoVec hu hv) (duoInj d) (duoInj k)
      (pair_shape hs ht hu hv a b)
    rw [evalHeight _ g hs ht d,evalHeight _ g hu hv k] at eq
    rw [← eq]
    exact atHeight r g hs ht d
  let A := M.singleton M.empty
  let B := M.singleton (one M)
  let C := M.singleton (two M)
  let D := plusSet M A B
  have ha := sole (real0 M)
  have hb := sole (show M.mem (one M) (Cantor M) from
    (M.power_spec _ _).mpr (fun _ q => (one_index _ q).symm ▸ M.infinity.1.1))
  have hc := sole (show M.mem (two M) (Cantor M) from (M.power_spec _ _).mpr
    (fun _ q => (idx q).elim (fun h => h.symm ▸ M.infinity.1.1) (fun h => h.symm ▸ (1:N M).ok)))
  have xa : Xh M A := win_xh ha
  have xb : Xh M B := win_xh hb
  have xc : Xh M C := win_xh hc
  have xd : Xh M D := win_xh ⟨ha.1.union hb.1,fun z hz =>
    ((plus_mem _ _ _ _).mp hz).elim (ha.2 z) (hb.2 z)⟩
  have xe := empty_Xh M
  have ea : M.mem M.empty A := (singleton_iff _ _).mpr rfl
  have ob : M.mem (one M) B := (singleton_iff _ _).mpr rfl
  have tc : M.mem (two M) C := (singleton_iff _ _).mpr rfl
  have e0 : M.empty ≠ A := fun q => M.empty_spec _ (q.symm ▸ ea)
  have es (x) : M.sub M.empty x := fun z hz => (M.empty_spec z hz).elim
  have ab : ¬ M.sub A B := fun p => onz M ((singleton_iff _ _).mp (p _ ea)).symm
  have ba : ¬ M.sub B A := fun p => onz M ((singleton_iff _ _).mp (p _ ob))
  have ad' : M.sub A D := fun _ k => (plus_mem _ _ _ _).mpr (.inl k)
  have bd : M.sub B D := fun _ k => (plus_mem _ _ _ _).mpr (.inr k)
  have t0 : two M ≠ M.empty := fun q => M.empty_spec _ ((congrArg (M.mem M.empty) q).mp (zi M))
  have t1 : two M ≠ one M := fun q => no_self M _ ((congrArg (M.mem (one M)) q).mp (oi M))
  have cd : ¬ M.sub C D := fun p => ((plus_mem _ _ _ _).mp (p _ tc)).elim
    (fun z => t0 ((singleton_iff _ _).mp z)) (fun z => t1 ((singleton_iff _ _).mp z))
  have ac : ¬ M.sub A C := fun p => t0 ((singleton_iff _ _).mp (p _ ea)).symm
  have neq {x y : M.obj} (p : ¬ M.sub x y) : x ≠ y := fun q => p (q ▸ fun _ k => k)
  let i := height M f e M.empty A
  let j := height M f e A B
  have inc {s t} (p : Xh M s) (q : Xh M t) (d : s ≠ t) (k : M.sub s t) :
      First M (root M f e s) (root M f e t) i :=
    h s t _ _ p q xe xa d e0 (iff_of_true k (es _))
      (iff_of_false (strictNS d k) (strictNS e0 (es _)))
  have cross {s t} (p : Xh M s) (q : Xh M t) (m : ¬ M.sub s t) (n : ¬ M.sub t s) :
      First M (root M f e s) (root M f e t) j :=
    h s t _ _ p q xa xb (neq m) (neq ab) (iff_of_false m ab) (iff_of_false n ba)
  have fb := inc xe xb (fun z => M.empty_spec _ (z.symm ▸ ob)) (es _)
  have fa := inc xe xa e0 (es _)
  have fab := cross xa xb ab ba
  have fad := inc xa xd (fun z => ba (z.symm ▸ bd)) ad'
  have fac := cross xa xc ac (fun sub => cd fun w m => ad' w (sub w m))
  have fdc := cross xd xc (fun sub => ac fun w m => sub w (ad' w m)) cd
  have eq : i = j := (internal_ord_compare fa.1 fab.1).elim id fun lt => lt.elim
    (fun z => (fad.triangle fac fdc z).elim) (fun z => (fab.triangle fa.symm fb.symm z).elim)
  refine ⟨e,l,i,g,fun s t p q d => ?_⟩
  by_cases m : M.sub s t
  · exact inc p q d m
  by_cases n : M.sub t s
  · exact (inc q p (Ne.symm d) n).symm
  rw [eq]
  exact cross p q m n

end IU332AD
