import CohenSlice16410

/-! Countable chain condition for the exact public Cohen forcing, inside
every model. Induct on its own natural numbers, not on external sizes. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410.GenericPair
open ZFCModel
universe u
variable (E : GenericPair.{u})

theorem bounded_step {n : E.ground.obj} (ih : E.BoundedAnti n) :
    E.BoundedAnti (E.ground.succ n) := by
  let M := E.ground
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
      refine slice_bound (t := M.ordered (M.ordered l m) b) ih (hd.sub sub)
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

theorem bounded_all (n) (hn : E.ground.mem n E.ground.omega) : E.BoundedAnti n := by
  let M := E.ground
  obtain ⟨P,hP⟩ := M.poset
  let H (n : M.obj) := ∀ d, M.sub d P →
    (∀ p q, M.mem p d → M.mem q d → (∃ r, M.mem r P ∧ M.sub p r ∧ M.sub q r) → p = q) →
    (∀ p, M.mem p d → M.AtMost p n) → M.AtMost d M.omega
  have equiv (m) : H m ↔ E.BoundedAnti m := by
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
    (by sets16410) ?_ (fun i _ h => (equiv _).mpr (E.bounded_step ((equiv i).mp h))) n hn
  change H M.empty
  intro d _ _ s
  apply sub_bound
  intro p hp
  obtain ⟨f,hf,_⟩ := s p hp
  have eq : p = M.empty := M.laws.ext p M.empty fun t =>
    ⟨fun h => (M.laws.empty_spec _ (hf.2 _ h).1).elim,fun h => (M.laws.empty_spec _ h).elim⟩
  rw [eq]
  exact M.laws.infinity.1.1

theorem build_ccc : E.CCC := by
  let M := E.ground
  intro d hd
  obtain ⟨r,hr⟩ := M.relate M.omega d (M.env d)
    (fun s => M.AtMost (s 1) (s 0)) (by sets16410)
  apply cover_bound (r := r) ⟨M.omega_card,.inl rfl⟩ (M.refl_bound M.omega)
  · intro p hp
    obtain ⟨n,hn,e⟩ := (hd.1 _ hp).1
    exact ⟨n,hn,(hr.2 _ _ hn hp).mpr (small_of_equinum e)⟩
  · intro n hn B e
    exact E.bounded_all n hn B (hd.sub fun _ t => ((e _).mp t).1)
      fun p hp => (hr.2 _ _ hn ((e _).mp hp).1).mp ((e _).mp hp).2

end IU16410.GenericPair
