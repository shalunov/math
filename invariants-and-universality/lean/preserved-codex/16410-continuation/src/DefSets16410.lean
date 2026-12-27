import SmallTables16410
/-! Internal set formation with parameters, and size estimates for
binary definable images. Used to build the constructible hierarchy. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
noncomputable section
namespace IU16410.Construct
open ZFCModel Stage
variable {M : ZFCModel.{0}} {X : Type} {C : M.Ctx X}
  {A B S k : M.obj} {a b : X → M.obj}

def collect (M : ZFCModel.{0}) (P : M.obj → Prop) : M.obj := by
  classical
  exact if h : ∃ A, ∀ x, M.mem x A ↔ P x then h.choose else M.empty

theorem collect_iff {P : M.obj → Prop} (h : ∃ A, ∀ x, M.mem x A ↔ P x)
    (x : M.obj) : M.mem x (collect M P) ↔ P x := by
  unfold collect; rw [dite_eq_left h]; exact h.choose_spec x

theorem collect_df (P : X → M.obj → Prop)
    (d : DP (bindC C) (fun z => P z.1 z.2))
    (v : ∀ z, ∃ A, ∀ x, M.mem x A ↔ P z x) :
    DF C (fun z => collect M (P z)) := by
  obtain ⟨l,r⟩ := d
  have d' : DP (bindC (bindC C)) (fun z => P z.1.1 z.2) := by
    refine ⟨l,fun k j => ?_⟩
    obtain ⟨q,t⟩ := r k (push (j 0) (fun i => j (i+2)))
    refine ⟨q,fun z w h => t (z.1.1,z.2) w ⟨h.1,?_⟩⟩
    rintro (_|i)
    · exact h.2 0
    exact h.2 (i+2)
  apply DF.graph
  have u : DP (bindC C) (fun z => ∀ x, M.mem x z.2 ↔ P z.1 x) :=
    DP.every ((DP.mem (DF.here _) (DF.here _).up).iff d')
  exact u.congr fun z => ⟨fun h => M.laws.ext _ _ fun x =>
    (h x).trans (collect_iff (v z.1) x).symm,fun e x => e.symm ▸ collect_iff (v z.1) x⟩

def sep (M : ZFCModel.{0}) (A : M.obj) (P : M.obj → Prop) :=
  collect M fun z => M.mem z A ∧ P z

theorem sep_iff {P : M.obj → Prop} (h : DP (singleC M) P) (z) :
    M.mem z (sep M A P) ↔ M.mem z A ∧ P z := collect_iff (M.defineSet A P h) z

theorem sep_df (ha : DF C a) (P : X → M.obj → Prop)
    (d : DP (bindC C) (fun z => P z.1 z.2)) (g : ∀ x, DP (singleC M) (P x)) :
    DF C (fun x => sep M (a x) (P x)) :=
  collect_df (fun x z => M.mem z (a x) ∧ P x z) ((DP.mem (DF.here _) ha.up).both d)
    (fun x => M.defineSet _ _ (g x))

def join (M : ZFCModel.{0}) (A B : M.obj) := M.sUnion (M.pair A B)
theorem join_iff (M : ZFCModel.{0}) (A B x : M.obj) :
    M.mem x (join M A B) ↔ M.mem x A ∨ M.mem x B := by
  constructor
  · intro h
    obtain ⟨w,p,m⟩ := (M.laws.union_spec _ _).mp h
    exact ((M.laws.pair_spec _ _ _).mp p).elim (fun t => .inl (t ▸ m)) (fun t => .inr (t ▸ m))
  exact fun t => t.elim (fun u => (both_in M A B).1 _ u) (fun u => (both_in M A B).2 _ u)

theorem join_df (u : DF C a) (v : DF C b) :
    DF C (fun x => join M (a x) (b x)) := by
  have e (x) := M.laws.ext (collect M (fun y => M.mem y (a x) ∨ M.mem y (b x)))
    (join M (a x) (b x)) (fun y =>
      (collect_iff ⟨_,join_iff M (a x) (b x)⟩ y).trans (join_iff M _ _ _).symm)
  rw [←show (fun x => collect M (fun y => M.mem y (a x) ∨ M.mem y (b x))) =
      (fun x => join M (a x) (b x)) from funext e]
  exact collect_df (fun x y => M.mem y (a x) ∨ M.mem y (b x))
    ((DP.mem (DF.here _) u.up).either (DP.mem (DF.here _) v.up))
    (fun _ => ⟨_,join_iff M _ _⟩)

theorem join_bound (h : M.InfiniteCard k) (x : M.AtMost A k) (y : M.AtMost B k) :
    M.AtMost (join M A B) k := by
  have p : M.mem A (M.pair A B) := (M.laws.pair_spec _ _ _).mpr (.inl rfl)
  have q : M.mem B (M.pair A B) := (M.laws.pair_spec _ _ _).mpr (.inr rfl)
  have fi : FiniteSet M (M.pair A B) := by
    apply finite_sub _ (finite_union (M.finite_single A) (M.finite_single B))
    intro z hz
    exact (join_iff M _ _ _).mpr (Or.imp (M.singleton_iff_mem _ _).mpr
      (M.singleton_iff_mem _ _).mpr ((M.laws.pair_spec _ _ _).mp hz))
  obtain ⟨r,f⟩ := M.defineRel (M.pair A B) (join M A B) (fun i z => M.mem z i) (by stage16410)
  apply cover_bound (r := r) h (finite_low fi h)
  · intro z hz
    obtain ⟨d,u,l⟩ := (M.laws.union_spec _ _).mp hz
    exact ⟨d,u,(f.2 _ _ u hz).mpr l⟩
  intro i u B' l
  have low : M.sub B' i := fun z hz => (f.2 _ _ u ((l z).mp hz).1).mp ((l z).mp hz).2
  exact ZFCModel.trans (sub_bound low) (((M.laws.pair_spec _ _ _).mp u).elim
    (fun e => e.symm ▸ x) (fun e => e.symm ▸ y))

def Bin (M : ZFCModel.{0}) (F : M.obj → M.obj → M.obj) :=
  ∀ {X : Type} {C : M.Ctx X} {u v}, DF C u → DF C v →
    DF C (fun z => F (u z) (v z))

def image (M : ZFCModel.{0}) (S A : M.obj) (F : M.obj → M.obj → M.obj) :=
  sep M S fun p => ∃ x y, M.mem x A ∧ M.mem y A ∧ p=F x y

theorem image_iff {F} (f : Bin M F) (p) : M.mem p (image M S A F) ↔
    M.mem p S ∧ ∃ x y, M.mem x A ∧ M.mem y A ∧ p=F x y := by
  apply sep_iff
  apply DP.some; apply DP.some; apply DP.both; · stage16410
  apply DP.both; · stage16410
  exact DP.eq DF.input2 (f DF.here1 (DF.here _))

theorem image_bound {F} (f : Bin M F) (h : M.InfiniteCard k) (u : M.AtMost A k) :
    M.AtMost (image M S A F) k := by
  obtain ⟨Z,p⟩ := M.cartesian A A
  obtain ⟨r,w⟩ := M.defineRel (image M S A F) Z (fun b z =>
    ∃ x y, z=M.ordered x y ∧ b=F x y) (by
      apply DP.some;apply DP.some;apply DP.both; · stage16410
      exact DP.eq DF.here3 (f DF.here1 (DF.here _)))
  refine ZFCModel.trans (disjoint_codes w ?_ ?_) (product_low p h u u)
  · intro b m
    obtain ⟨_,x,y,a,c,l⟩ := (image_iff f b).mp m
    exact ⟨_,(p _).mpr ⟨_,_,a,c,rfl⟩,x,y,rfl,l⟩
  rintro x y z _ _ _ ⟨a,b,t,rfl⟩ ⟨c,d,v,rfl⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (t.symm.trans v)
  rfl
end IU16410.Construct
