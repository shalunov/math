import FiniteConditions16410

/-! Ground-only transport of the existing public Cohen slice and ccc
argument (CohenSlice16410 and CohenCCC16410). Those earlier theorems were
stated on the ground projection of a completed GenericPair. Here their
ground proof runs before a quotient ZFC model or cardinal-preservation
statement is available. The original proof files are unchanged. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU16410.CohenRealization
open ZFCModel
universe u

def GroundAntichain (M : ZFCModel.{u}) (d : M.obj) : Prop :=
  (∀ p, M.mem p d → M.AddCondition p) ∧
  ∀ p q, M.mem p d → M.mem q d →
    (∃ r, M.AddCondition r ∧ M.sub p r ∧ M.sub q r) → p = q

def GroundCCC (M : ZFCModel.{u}) : Prop :=
  ∀ d, GroundAntichain M d → M.AtMost d M.omega

theorem ground_ccc_matches_original (E : GenericPair.{u}) :
    GroundCCC E.ground ↔ E.CCC := Iff.rfl

variable {M : ZFCModel.{u}}

def GroundBoundedAnti (M : ZFCModel.{u}) (n : M.obj) :=
  ∀ d, GroundAntichain M d → (∀ p, M.mem p d → M.AtMost p n) →
    M.AtMost d M.omega

theorem GroundAntichain.sub {d b : M.obj} (h : GroundAntichain M d) (s : M.sub b d) :
    GroundAntichain M b :=
  ⟨fun p hp => h.1 p (s _ hp),fun p q hp hq => h.2 p q (s _ hp) (s _ hq)⟩

theorem ground_slice_bound {n B t : M.obj} (ih : GroundBoundedAnti M n) (h : GroundAntichain M B)
    (sz : ∀ p, M.mem p B → M.AtMost p (M.succ n))
    (fixed : ∀ p, M.mem p B → M.mem t p) : M.AtMost B M.omega := by
  obtain ⟨P,hP⟩ := M.poset
  let rem (p a : M.obj) := ∀ z, M.mem z a ↔ M.mem z p ∧ ¬z = t
  obtain ⟨D,hD⟩ := M.cut P (push B (M.env t))
    (fun s => ∃ p, M.mem p (s 1) ∧ ∀ z, M.mem z (s 0) ↔ M.mem z p ∧ ¬ z = s 2)
    (by sets16410)
  change ∀ a, M.mem a D ↔ M.mem a P ∧ ∃ p, M.mem p B ∧ rem p a at hD
  have ax (a) (ha : M.mem a D) := (hP a).mp ((hD a).mp ha).1
  have anti : GroundAntichain M D := by
    refine ⟨ax,?_⟩
    rintro a b ha hb ⟨r,hr,u,v⟩
    obtain ⟨_,p,hp,e⟩ := (hD _).mp ha
    obtain ⟨_,q,hq,f⟩ := (hD _).mp hb
    have eq : p = q := by
      apply h.2 p q hp hq
      apply compatible (h.1 _ hp) (h.1 _ hq)
      intro i j x y l m
      by_cases lx : M.ordered (M.ordered i j) x = t
      · exact (h.1 _ hq).2.2 i j x y (show M.mem (M.ordered (M.ordered i j) x) q from by rw [lx]; exact fixed _ hq) m
      by_cases my : M.ordered (M.ordered i j) y = t
      · exact (h.1 _ hp).2.2 i j x y l (show M.mem (M.ordered (M.ordered i j) y) p from by rw [my]; exact fixed _ hp)
      exact hr.2.2 i j x y (u _ ((e _).mpr ⟨l,lx⟩)) (v _ ((f _).mpr ⟨m,my⟩))
    subst q
    exact M.laws.ext a b fun z => (e z).trans (f z).symm
  have bound := ih D anti fun a ha => by
    obtain ⟨_,p,hp,e⟩ := (hD _).mp ha
    exact delete_bound (sz _ hp) (fixed _ hp) (fun _ ht => ((e _).mp ht).1)
      (fun ht => ((e _).mp ht).2 rfl)
  obtain ⟨R,hR⟩ := M.relate B D (M.env t)
    (fun s => ∀ z, M.mem z (s 1) ↔ M.mem z (s 0) ∧ ¬z = s 2) (by sets16410)
  change M.Rel B D R rem at hR
  refine ZFCModel.trans (disjoint_codes hR ?_ ?_) bound
  · intro p hp
    obtain ⟨a,e⟩ := M.cut p (M.env t) (fun s => ¬s 0 = s 1) (by sets16410)
    have s : M.sub a p := fun _ u => ((e _).mp u).1
    have u := h.1 _ hp
    have q : M.AddCondition a := ⟨finite_sub s u.1,fun _ v => u.2.1 _ (s _ v),
      fun i j x y v w => u.2.2 i j x y (s _ v) (s _ w)⟩
    exact ⟨a,(hD a).mpr ⟨(hP _).mpr q,p,hp,e⟩,e⟩
  · intro p q a hp hq _ e f
    apply M.laws.ext
    intro z
    by_cases t' : z = t
    · subst z
      exact ⟨fun _ => fixed _ hq,fun _ => fixed _ hp⟩
    exact ⟨fun v => ((f z).mp ((e z).mpr ⟨v,t'⟩)).1,
      fun v => ((e z).mp ((f z).mpr ⟨v,t'⟩)).1⟩

variable (M)

theorem ground_bounded_step {n : M.obj} (ih : GroundBoundedAnti M n) :
    GroundBoundedAnti M (M.succ n) := by
  intro d hd sz
  by_cases non : ∃ p, M.mem p d ∧ ∃ t, M.mem t p
  · obtain ⟨p,hp,t,ht⟩ := non
    obtain ⟨a,ha,e⟩ := (hd.1 p hp).1
    have sp := ZFCModel.trans (small_of_equinum e) (sub_bound (M.omega_ord.1 _ ha))
    have s2 := sub_bound (M.omega_ord.1 _
      (M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ M.laws.infinity.1.1)))
    obtain ⟨I,hI⟩ := M.cartesian p M.two
    obtain ⟨A,hA⟩ := M.cartesian M.omega M.omega
    have count := ZFCModel.trans (product_bound hI hA sp s2) (M.omega_square hA)
    obtain ⟨r,hr⟩ := M.relate I d (M.env p)
      (fun s => ∃ y z u b, s 0 = M.ordered y b ∧ y = M.ordered z u ∧ M.atPair (s 1) z b)
      (by sets16410)
    change M.Rel I d r (fun i q => ∃ y z u b, i = M.ordered y b ∧ y = M.ordered z u ∧
      M.atPair q z b) at hr
    apply cover_bound (r := r) ⟨M.omega_card,.inl rfl⟩ count
    · intro q hq
      apply Classical.byContradiction
      intro no
      have miss (i j x y) (u : M.bit p i j x) (v : M.bit q i j y) : False := by
        obtain ⟨_,_,b,_,_,hb,eq⟩ := (hd.1 q hq).2.1 _ v
        have ey : y = b := (ordered_inj (M := M) eq).2
        subst b
        have dom := (hI _).mpr ⟨_,_,u,hb,rfl⟩
        exact no ⟨_,dom,(hr.2 _ _ dom hq).mpr ⟨_,_,_,_,rfl,rfl,v⟩⟩
      have eq := hd.2 _ _ hp hq (compatible (hd.1 _ hp) (hd.1 _ hq)
        (fun i j x y a b => (miss i j x y a b).elim))
      subst q
      obtain ⟨i,j,x,_,_,_,e⟩ := (hd.1 _ hp).2.1 _ ht
      rw [e] at ht
      exact miss i j x x ht ht
    · intro i hi B hB
      have sub : M.sub B d := fun _ h => ((hB _).mp h).1
      obtain ⟨y,b,hy,_,rfl⟩ := (hI _).mp hi
      obtain ⟨l,m,u,_,_,_,ey⟩ := (hd.1 _ hp).2.1 _ hy
      refine ground_slice_bound (t := M.ordered (M.ordered l m) b) ih (hd.sub sub)
        (fun _ h => sz _ (sub _ h)) ?_
      intro q hq
      obtain ⟨v,z,c,b',ev,ez,p'⟩ := (hr.2 _ _ hi (sub _ hq)).mp ((hB _).mp hq).2
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ev
      have eq := (ordered_inj (M := M) (ey.symm.trans ez)).1
      subst z
      exact p'
  · apply sub_bound
    intro p hp
    have eq : p = M.empty := M.laws.ext p M.empty fun t =>
      ⟨fun h => (non ⟨p,hp,t,h⟩).elim,fun h => (M.laws.empty_spec t h).elim⟩
    rw [eq]
    exact M.laws.infinity.1.1

theorem ground_bounded_all (n) (hn : M.mem n M.omega) : GroundBoundedAnti M n := by
  obtain ⟨P,hP⟩ := M.poset
  let H (n : M.obj) := ∀ d, M.sub d P →
    (∀ p q, M.mem p d → M.mem q d → (∃ r, M.mem r P ∧ M.sub p r ∧ M.sub q r) → p = q) →
    (∀ p, M.mem p d → M.AtMost p n) → M.AtMost d M.omega
  have equiv (m) : H m ↔ GroundBoundedAnti M m := by
    constructor
    · intro h d hd
      apply h d (fun _ t => (hP _).mpr (hd.1 _ t))
      rintro p q hp hq ⟨r,hr,u,v⟩
      exact hd.2 _ _ hp hq ⟨_,(hP _).mp hr,u,v⟩
    · intro h d s a
      apply h d
      refine ⟨fun _ t => (hP _).mp (s _ t),?_⟩
      rintro p q hp hq ⟨r,hr,u,v⟩
      exact a _ _ hp hq ⟨_,(hP _).mpr hr,u,v⟩
  apply (equiv n).mp
  refine M.induct (push P (M.env M.omega))
    (fun s => ∀ d, M.sub d (s 1) →
      (∀ p q, M.mem p d → M.mem q d → (∃ r, M.mem r (s 1) ∧ M.sub p r ∧ M.sub q r) → p = q) →
      (∀ p, M.mem p d → M.AtMost p (s 0)) → M.AtMost d (s 2))
    (by sets16410) ?_ (fun i _ h => (equiv _).mpr (ground_bounded_step M ((equiv i).mp h))) n hn
  change H M.empty
  intro d _ _ s
  apply sub_bound
  intro p hp
  obtain ⟨f,hf,_⟩ := s p hp
  have eq : p = M.empty := M.laws.ext p M.empty fun t =>
    ⟨fun h => (M.laws.empty_spec _ (hf.2 _ h).1).elim,fun h => (M.laws.empty_spec _ h).elim⟩
  rw [eq]
  exact M.laws.infinity.1.1

theorem ground_build_ccc : GroundCCC M := by
  intro d hd
  obtain ⟨r,hr⟩ := M.relate M.omega d (M.env d)
    (fun s => M.AtMost (s 1) (s 0)) (by sets16410)
  apply cover_bound (r := r) ⟨M.omega_card,.inl rfl⟩ (M.refl_bound M.omega)
  · intro p hp
    obtain ⟨n,hn,e⟩ := (hd.1 _ hp).1
    exact ⟨n,hn,(hr.2 _ _ hn hp).mpr (small_of_equinum e)⟩
  · intro n hn B e
    exact ground_bounded_all M n hn B (hd.sub fun _ t => ((e _).mp t).1)
      fun p hp => (hr.2 _ _ hn ((e _).mp hp).1).mp ((e _).mp hp).2

end IU16410.CohenRealization

#print axioms IU16410.CohenRealization.ground_ccc_matches_original
#print axioms IU16410.CohenRealization.ground_slice_bound
#print axioms IU16410.CohenRealization.ground_build_ccc
