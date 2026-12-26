import FiniteConditions16410

/-! Removing a common literal preserves incompatibility on a slice. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410.GenericPair
open ZFCModel
universe u
variable {E : GenericPair.{u}}

def BoundedAnti (E : GenericPair.{u}) (n : E.ground.obj) :=
  ∀ d, E.Antichain d → (∀ p, E.ground.mem p d → E.ground.AtMost p n) →
    E.ground.AtMost d E.ground.omega

theorem Antichain.sub {d b : E.ground.obj} (h : E.Antichain d) (s : E.ground.sub b d) :
    E.Antichain b :=
  ⟨fun p hp => h.1 p (s _ hp),fun p q hp hq => h.2 p q (s _ hp) (s _ hq)⟩

theorem slice_bound {n B t : E.ground.obj} (ih : E.BoundedAnti n) (h : E.Antichain B)
    (sz : ∀ p, E.ground.mem p B → E.ground.AtMost p (E.ground.succ n))
    (fixed : ∀ p, E.ground.mem p B → E.ground.mem t p) : E.ground.AtMost B E.ground.omega := by
  let M := E.ground
  obtain ⟨P,hP⟩ := M.poset
  let rem (p a : M.obj) := ∀ z, M.mem z a ↔ M.mem z p ∧ ¬z = t
  obtain ⟨D,hD⟩ := M.cut P (push B (M.env t))
    (fun s => ∃ p, M.mem p (s 1) ∧ ∀ z, M.mem z (s 0) ↔ M.mem z p ∧ ¬ z = s 2)
    (by sets16410)
  change ∀ a, M.mem a D ↔ M.mem a P ∧ ∃ p, M.mem p B ∧ rem p a at hD
  have ax (a) (ha : M.mem a D) := (hP a).mp ((hD a).mp ha).1
  have anti : E.Antichain D := by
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

end IU16410.GenericPair
