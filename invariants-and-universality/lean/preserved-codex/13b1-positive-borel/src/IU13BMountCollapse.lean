import IU13BMountRebound
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

/-- Repetitions in the enumerating graph are allowed. -/
theorem collapse_pullback (t : M.isTrans B) (m : M.Map G V B) (o : M.Onto G V B)
    (r : M.Rel V V μ (fun i j => M.mem (M.app G i) (M.app G j))) :
    BoundedRead M V μ G B := by
  have dom z a (e : M.atPair μ z a) : M.mem z V := by
    obtain ⟨_,_,u,_,v⟩ := r.1 _ e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) v
    exact u
  refine ⟨?_,fun _ _ e => dom _ _ e,fun _ a => ⟨(m.2 _ a).2,(m.2 _ a).1⟩,
    fun _ _ e => map_at m e,?_⟩
  · intro U sub ex
    obtain ⟨C,c⟩ := M.cut B (push U (M.env G))
      (fun v => ∃ i, M.mem i (v 1) ∧ M.atPair (v 2) i (v 0)) (by sets16410)
    change ∀ y, M.mem y C ↔ M.mem y B ∧ ∃ i, M.mem i U ∧ M.atPair G i y at c
    obtain ⟨i,iu⟩ := ex
    have cn := (c _).mpr ⟨(m.2 _ (sub _ iu)).1,i,iu,(m.2 _ (sub _ iu)).2⟩
    obtain ⟨y,yc,l⟩ := M.laws.foundation _ (nonempty_set cn)
    obtain ⟨_,j,ju,e⟩ := (c _).mp yc
    refine ⟨j,ju,?_⟩
    intro k ku kj
    have w := m.2 _ (sub _ ku)
    have q := (r.2 _ _ (sub _ ku) (sub _ ju)).mp kj
    change M.mem (M.app G k) (M.app G j) at q
    rw [map_at m e] at q
    exact l _ q ((c _).mpr ⟨w.1,k,ku,w.2⟩)
  intro i iv y
  constructor
  · intro d
    obtain ⟨k,kv,rfl⟩ := o _ (t _ (m.2 _ iv).1 _ d)
    exact ⟨k,(r.2 _ _ kv iv).mpr d,rfl⟩
  rintro ⟨k,v,rfl⟩
  exact (r.2 _ _ (dom _ _ v) iv).mp v

theorem RegularCut.recover (c : RegularCut M Y α H J) (w : M.mem M.omega α)
    (small : NoCofinalMap M Y V α) (y : Local M Y) (b : Bounds M Y)
    (my : M.mem μ Y) (vy : M.mem V Y)
    (t : M.isTrans B) (m : M.Map G V B) (o : M.Onto G V B)
    (r : M.Rel V V μ (fun i j => M.mem (M.app G i) (M.app G j))) : M.mem B Y := by
  have h := (collapse_pullback t m o r).rebound y b my vy c w small
  obtain ⟨I,C,_,cy,p,q,_,s⟩ := h.internal y b my vy c.inner
  have cb : C = B := by
    apply M.laws.ext
    intro z
    constructor
    · intro u
      obtain ⟨i,iv,rfl⟩ := q _ u
      rw [←s _ iv]
      exact (m.2 _ iv).1
    intro u
    obtain ⟨i,iv,rfl⟩ := o _ u
    rw [s _ iv]
    exact (p.2 _ iv).1
  exact cb ▸ cy
end IU13B1.Neeman
