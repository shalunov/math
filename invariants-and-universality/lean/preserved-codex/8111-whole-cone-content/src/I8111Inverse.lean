import I8111Merge

/-! The actual limit covering and the agreement between every stage and the initial projection on limit paths. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Tower
universe u
variable {M : Model.{u}}
open Classical Internal
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T T₀ T₁ : Tree M} {r : Prop} {K : M.obj} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}

variable {R S₀ S₁ : Γ → Tree M} {ι : Γ → N M}
variable {E Z : M.obj}

variable {Φ : N M → M.obj → Prop} {π : N M → M.obj → M.obj}

variable {ac : Brief824.Relative.choice M.toSets} {sys : System T k E A}


def inverse (sys : System T k E A) (ac : Brief824.Relative.choice M.toSets) :
    Cover (limit sys ac) (stage A 0) where
  node := coord A 0
  first := systemMap (limit sys ac) A True k 0
  second := systemMap (limit sys ac) A False k 0
  projection := coordinate sys ac 0
  levels := by
    intro r
    by_cases e : r
    · rw [propext (iff_true_intro e),chooseSide,ite_true]
      exact system_levels _ _ _ _
    rw [propext (iff_false_intro e),chooseSide,ite_false]
    exact system_levels _ _ _ _
  lift := by
    intro r s v p t h
    have e : chooseSide M r (systemMap (limit sys ac) A True k 0) (systemMap (limit sys ac) A False k 0) =
        systemMap (limit sys ac) A r k 0 := by
      by_cases b : r
      · rw [propext (iff_true_intro b),chooseSide,ite_true]
      rw [propext (iff_false_intro b),chooseSide,ite_false]
    rw [e] at h
    obtain ⟨b,w,a⟩ := whole_thread v ⟨t,h⟩
    have paths : Paths A b := ⟨w.1,fun i => ⟨(w.2 i).1.1,(w.2 i).2⟩⟩
    refine ⟨_,paths.path sys ac,reflects v (paths.path sys ac) ?_,(paths.projects sys ac 0).trans a⟩
    intro i
    rw [paths.projects sys ac]
    exact (w.2 i).1.2

theorem inverse_fixing (sys : System T k E A) (ac : Brief824.Relative.choice M.toSets) :
    Anchored (inverse sys ac) k := by
  constructor
  · have u := coord_inverse sys ac 0
    rw [p0] at u
    exact u
  intro r n l s v
  have m : (inverse sys ac).table r = systemMap (limit sys ac) A r k 0 := by
    by_cases b : r
    · simp only [propext (iff_true_intro b),Cover.table,inverse,chooseSide,ite_true]
    simp only [propext (iff_false_intro b),Cover.table,inverse,chooseSide,ite_false]
  rw [m,system_send v]
  exact ((transports v).2 0).1.2 (by rwa [p0])

theorem path_link (h : Path (limit sys ac) p) (i : N M) :
    project M (arrow A i) (project M (coord A (S i)) p) = project M (coord A i) p := by
  have j := coordinate sys ac (S i)
  have y := sys.projection i
  apply path_ext (y.path (j.path h)) ((coordinate sys ac i).path h)
  intro n
  rw [y.at_cut (j.path h),j.at_cut h,(coordinate sys ac i).at_cut h,compatible sys i (h.2 n)]

theorem base_eq (h : Path (limit sys ac) p) (i : N M) :
    project M (baseMap A i) (project M (coord A i) p) =
      project M (baseMap A 0) (project M (coord A 0) p) := by
  apply D.ind (r:=fun j => project M (baseMap A j) (project M (coord A j) p) =
    project M (baseMap A 0) (project M (coord A 0) p)) _ rfl _ i
  · let n := Num.norm (V.root M)
    exact (projectedD (groundD (atD A n)) (projectedD (coordD A n) (V.const _))).eq (V.const _)
  intro j ih
  have u : baseMap A (S j) = chain M (stage A (S j)).nodes (arrow A j) (baseMap A j) :=
    (sys.next j).2.2.1
  rw [u,(sys.projection j).comp_path (sys.projects j) ((coordinate sys ac _).path h),path_link h j,ih]

theorem opens_at (sys : System T k E A) (ac : Brief824.Relative.choice M.toSets) (i : N M) :
    OpenOn (limit sys ac) (fun p =>
      M.mem (project M (baseMap A 0) (project M (coord A 0) p)) (read M E i.v)) := by
  have h := (sys.next i).2.2.2
  rw [sys.numbered] at h
  have u : OpensOver (stage A (S i)) (arrow A i) (baseMap A i) (read M E i.v) := h
  apply (OpenOn.pull u (coordinate sys ac (S i))).congr
  intro p v
  rw [path_link v i,base_eq v i]

end IU8111DC.TreeGame.Challenge.Tower
