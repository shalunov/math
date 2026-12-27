import IU311Whole
open IU16410 IU823FO IU311Internal
noncomputable section
namespace IU332AD
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000

abbrev one (M : Model.{u}) := (1 : N M).v
theorem iz (M : Model.{u}) : M.mem M.empty (one M) := next (0 : N M)
theorem onOrd (M : Model.{u}) : M.Ordinal (one M) := ordinal_succ (empty_is_ordinal _)

def XS (M : Model.{u}) := cut M (SetsH M) (X M)
theorem memXS (M : Model.{u}) (x : M.obj) : M.mem x (XS M) ↔ X M x := by
  rw [XS,mem_cut _ (dX (V.root M)),mem_setsH]
  exact ⟨And.right,fun h => ⟨h.1,h⟩⟩

def Emb (M : Model.{u}) (A B f : M.obj) :=
  On M A f ∧ Injects M A f ∧ ∀ x, M.mem x A → M.mem (read M f x) B

theorem real0 (M : Model.{u}) : M.mem M.empty (Cantor M) :=
  (M.power_spec _ _).mpr fun x hx => (M.empty_spec x hx).elim

theorem nontrivial (M : Model.{u}) : ∃ s t, Xh M s ∧ Xh M t ∧ s ≠ t := by
  refine ⟨_,_,empty_Xh M,win_xh (sole (real0 M)),fun h => M.empty_spec M.empty ?_⟩
  exact (congrArg (M.mem M.empty) h).mpr ((singleton_iff _ _).mpr rfl)

def ListOp (M : Model.{u}) (h : M.obj) :=
  tab M (Inputs M (one M)) fun t => read M h (read M t M.empty)
theorem list_read (h : M.obj) :
    On M (Inputs M (one M)) (ListOp M h) ∧
    ∀ t, Input M (one M) t → read M (ListOp M h) t = read M h (read M t M.empty) := by
  have p := tab_spec (M:=M) (f:=fun t => read M h (read M t M.empty))
    (Inputs M (one M)) (by fo)
  exact ⟨p.1,fun t ht => p.2 t ((mem_inputs _ _).mpr ht)⟩

theorem list_family {h : M.obj} (inj : Emb M (XS M) (SetsH M) h) :
    Family M (one M) (unary M (one M)) (unary M (ListOp M h)) (Xh M) := by
  refine ⟨onOrd _,(unary_spec _).1,(unary_spec _).1,fun j hj => ?_⟩
  rw [(unary_spec _).2 _ hj,(unary_spec _).2 _ hj]
  refine ⟨(1 : N M).ok,(list_read _).1,fun t ht => ?_⟩
  rw [(list_read _).2 _ ht]
  exact (mem_setsH _ _).mp (inj.2.2 _ ((memXS M _).mpr (ht.2.2 _ (iz M))))

def Single (M : Model.{u}) (h e F w : M.obj) :=
  Block M (one M) (unary M (one M)) (unary M (ListOp M h)) e
    (one M) (unary M M.empty) (one M) F w

theorem unary_block {h e l : M.obj} (copy : Copy M e l)
    (laws : Sections M (one M) (unary M (one M)) (unary M (ListOp M h)) e)
    (inj : Emb M (XS M) (SetsH M) h) :
    (∀ s, Xh M s → ∀ w, M.mem w (read M h (read M e s)) ↔
      ∃ F, Small M F ∧ M.sub F s ∧ Single M h e F w) ∧
    (∀ F G w, Single M h e F w → Single M h e G w → F = G) ∧
    ∀ F, Small M F → M.sub F (Cantor M) →
      ∃ B, X M B ∧ ∀ w, M.mem w B ↔ Single M h e F w := by
  let a := unary M M.empty
  let b := one M
  let L := unary M (ListOp M h)
  have cell : Cell M b (unary M b) b a b := by
    refine ⟨⟨(1 : N M).ok,(unary_spec _).1,fun i hi => ?_⟩,fun _ h => h,
      fun hn => M.empty_spec _ ((congrArg (M.mem M.empty) hn).mp (iz M))⟩
    rw [(unary_spec _).2 _ hi]
    exact ⟨iz M,(unary_spec _).2 _ (iz M)⟩
  obtain ⟨pieces,uniq,big,_⟩ := laws _ _ _ cell
  have emit (s) (hs : Xh M s) (w) :
      Emits M L e b a b s w ↔ M.mem w (read M h (read M e s)) := by
    have r (i) (hi : M.mem i b) : read M (read M L (read M a i))
        (unary M (read M e s)) = read M h (read M e s) := by
      unfold L a
      rw [(unary_spec _).2 _ hi,(unary_spec _).2 _ (iz M),
        (list_read _).2 _ (one_input (copy.2.2.1 s hs)),(unary_spec _).2 _ (iz M)]
    refine ⟨fun p => r _ (iz M) ▸ (p _ (iz M)).mp (iz M),fun p i hi => ?_⟩
    rw [r i hi]
    exact ⟨fun _ => p,fun _ => hi⟩
  refine ⟨fun s hs w => (emit s hs w).symm.trans (pieces s hs w),uniq,big ?_⟩
  obtain ⟨s,t,hs,ht,d⟩ := nontrivial M
  apply byContradiction
  intro no
  have sub (x y) (hx : Xh M x) (hy : Xh M y) :
      M.sub (read M h (read M e x)) (read M h (read M e y)) := by
    intro w hw
    apply (emit y hy w).mp
    exact byContradiction fun n => no ⟨x,y,w,hx,hy,(emit x hx w).mpr hw,n⟩
  apply d
  apply copy.2.1 _ _ ((mem_setsH _ _).mpr hs) ((mem_setsH _ _).mpr ht)
  apply inj.2.1 _ _ ((memXS M _).mpr (copy.2.2.1 _ hs)) ((memXS M _).mpr (copy.2.2.1 _ ht))
  exact M.ext _ _ fun _ => ⟨sub s t hs ht _,sub t s ht hs _⟩

theorem free_copy (ad : AD M) {h : M.obj} (inj : Emb M (XS M) (SetsH M) h) :
    ∃ e l, Copy M e l ∧
      (∀ r, M.mem r (Cantor M) → ∃ w, Single M h e (M.singleton r) w ∧
        ∀ s, Xh M s → (M.mem w (read M h (read M e s)) ↔ M.mem r s)) ∧
      ∀ s t, Xh M s → Xh M t →
       (M.sub (read M h (read M e s)) (read M h (read M e t)) ↔ M.sub s t) := by
  obtain ⟨e,l,c,_,_,_,sec⟩ := printed_canonical_3_1_1 M ad _ _ _ _ _ _
    (list_family inj) (family_empty M M.Ordinal)
  obtain ⟨pieces,uniq,big⟩ := unary_block c sec inj
  have sing (r) (hr : M.mem r (Cantor M)) : ∃ w, Single M h e (M.singleton r) w ∧
      ∀ s, Xh M s → (M.mem w (read M h (read M e s)) ↔ M.mem r s) := by
    obtain ⟨sm,sub⟩ := sole hr
    obtain ⟨B,⟨_,g,_,_,hit⟩,spec⟩ := big _ sm sub
    have hw := (spec _).mp (hit _ M.infinity.1.1)
    refine ⟨_,hw,fun s hs => (pieces _ hs _).trans ⟨?_,?_⟩⟩
    · rintro ⟨F,_,inc,inF⟩
      rw [uniq _ _ _ inF hw] at inc
      exact inc _ ((singleton_iff _ _).mpr rfl)
    · exact fun rs => ⟨_,sm,fun x hx => ((singleton_iff _ _).mp hx).symm ▸ rs,hw⟩
  refine ⟨e,l,c,sing,fun s t hs ht => ⟨?_,?_⟩⟩
  · intro sub r hr
    obtain ⟨w,_,p⟩ := sing r (hs.sub _ hr)
    exact (p t ht).mp (sub w ((p s hs).mpr hr))
  · intro sub w hw
    obtain ⟨F,sm,inc,b⟩ := (pieces _ hs _).mp hw
    exact (pieces _ ht _).mpr ⟨F,sm,fun z hz => sub _ (inc z hz),b⟩

end IU332AD
