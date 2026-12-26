import IU641Tuples
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


def splice (M : Model.{u}) (x y : M.obj) (k : N M) :=
  pick M.empty (IsSeq fun j : N M => if j < k then read M x j.v else read M y j.v)

theorem splice_seq (M : Model.{u}) (x y : M.obj) (k : N M) :
    IsSeq (fun j : N M => if j < k then read M x j.v else read M y j.v) (splice M x y k) := by
  apply pick_set
  apply seq_exists
  apply V.ite <;> fo

theorem splice_grid {x y : M.obj} (hx : M.mem x (grid M)) (hy : M.mem y (grid M)) (k : N M) :
    M.mem (splice M x y k) (grid M) := by
  have e := splice_seq M x y k
  apply (space_spec _ _ _).mpr
  refine ⟨fun z => (e z).trans (by simp only [seq_read e]),?_⟩
  intro i
  rw [seq_read e]
  split
  · exact ((space_spec _ _ _).mp hx).2 i
  · exact ((space_spec _ _ _).mp hy).2 i

def Shared (M : Model.{u}) (k : N M) (x y : M.obj) :=
  M.mem x (grid M) ∧ M.mem y (grid M) ∧ ∀ j : N M, j < k → read M x j.v = read M y j.v

def Pass (M : Model.{u}) (U : M.obj) (k : N M) (x y : M.obj) :=
  ∀ n : N M, M.mem (M.ordered x y) (read M U (cp k n).v)

def Splits (M : Model.{u}) (x y : M.obj) (k : N M) :=
  ∀ n : N M, ∃ m : N M, n ≤ m ∧
    ¬ (M.mem m.v (read M x k.v) ↔ M.mem m.v (read M y k.v))

/-- A single marked output, triangular over all rows. No definability
restriction is imposed on the test map f. -/
def Triangle (M : Model.{u}) (U F : M.obj) :=
  GraphOn M F (grid M) (grid M) ∧
  ∀ x y, M.mem x (grid M) → M.mem y (grid M) →
    (E3 M (read M F x) (read M F y) ↔ E3 M x y) ∧
    (∀ j : N M, (∀ r : N M, r ≤ j → E0 M (read M x r.v) (read M y r.v)) →
      E0 M (read M (read M F x) j.v) (read M (read M F y) j.v)) ∧
    ∀ k, Splits M x y k →
      Pass M U k (read M F x) (splice M (read M F x) (read M F y) k)

def Avoids (M : Model.{u}) (U f z : M.obj) :=
  ∀ k x y, Shared M k x y → ¬ E3 M x y → Pass M U k x y →
    read M f (t2 M (cls3 M x) (cls3 M y)) ≠ z

theorem least_split {x y : M.obj} (ne : ¬ E3 M x y) :
    ∃ k : N M, Splits M x y k ∧
      ∀ r : N M, r < k → E0 M (read M x r.v) (read M y r.v) := by
  have ex : ∃ k : N M, ¬ E0 M (read M x k.v) (read M y k.v) :=
    Classical.byContradiction fun no => ne fun k => Classical.byContradiction fun a => no ⟨k,a⟩
  obtain ⟨k,h,e⟩ := first_exists (p:=fun k => ¬ E0 M (read M x k.v) (read M y k.v))
    (by unfold E0; fo) ex
  refine ⟨k,?_,fun r hr => Classical.byContradiction (e _ hr)⟩
  intro n
  exact Classical.byContradiction fun no =>
    h ⟨n,fun m hm => Classical.byContradiction fun a => no ⟨m,hm,a⟩⟩

theorem mixed_pair {U F x y : M.obj} (t : Triangle M U F)
    (hx : M.mem x (grid M)) (hy : M.mem y (grid M)) (ne : ¬ E3 M x y) :
    ∃ k v, Shared M k (read M F x) v ∧ ¬ E3 M (read M F x) v ∧
      Pass M U k (read M F x) v ∧ cls3 M v = cls3 M (read M F y) := by
  obtain ⟨k,s,h⟩ := least_split ne
  obtain ⟨red,tri,p⟩ := t.2 x y hx hy
  let u := read M F x
  let v := read M F y
  have hu := t.1.2 _ hx
  have hv := t.1.2 _ hy
  have e : E3 M (splice M u v k) v := by
    intro j
    rw [seq_read (splice_seq _ _ _ _)]
    split
    next l => exact tri _ fun r hr => h r (llt hr l)
    next => exact E0_refl M _
  refine ⟨k,_,⟨hu,splice_grid hu hv k,?_⟩,?_,p k s,(cls3_eq hv).mpr e⟩
  · intro j hj
    rw [seq_read (splice_seq _ _ _ _),ite_eq_left hj]
  · intro g
    exact ne (red.mp fun j => E0_trans (g j) (e j))

theorem binary_image {f z U F : M.obj} (t : Triangle M U F) (a : Avoids M U f z) :
    ∃ B, Full M (X3 M) B ∧
      ∀ x y, M.mem x B → M.mem y B → x ≠ y → read M f (t2 M x y) ≠ z := by
  obtain ⟨B,b,e⟩ := quotient_image (cls3V (V.root M)) (cls3V ((V.const F).rd (V.root M)))
    (X3_spec M) (fun x hx => (X3_spec M _).mpr ⟨_,t.1.2 _ hx,rfl⟩)
    (fun x y hx hy => (cls3_eq (t.1.2 _ hy)).trans
      ((t.2 _ _ hx hy).1.trans (cls3_eq hy).symm))
  refine ⟨B,b,?_⟩
  intro u v hu hv n
  obtain ⟨x,hx,rfl⟩ := (e _).mp hu
  obtain ⟨y,hy,rfl⟩ := (e _).mp hv
  have ne : ¬ E3 M x y := fun h => n ((cls3_eq (t.1.2 _ hy)).mpr ((t.2 _ _ hx hy).1.mpr h))
  obtain ⟨k,w,hw,d,p,l⟩ := mixed_pair t hx hy ne
  rw [← l]
  exact a k _ _ hw d p

/-- Assemble a total list of the unique exceptional labels by replacement,
filling empty sections with the empty set. -/
theorem escape_roster {bad : N M → M.obj → Prop}
    (d : D (base M).up (fun z => bad (asN M z.1) z.2))
    (one : ∀ k x y, M.mem x (X3 M) → M.mem y (X3 M) → bad k x → bad k y → x = y) :
    ∃ z, M.mem z (grid M) ∧ M.mem (cls3 M z) (X3 M) ∧ ∀ k, ¬ bad k (cls3 M z) := by
  let b (i : M.obj) := pick M.empty fun q => M.mem q (X3 M) ∧ bad (asN M i) q
  have vb : V (base M) b := V.pick (V.const _) (((V.last _).mem (V.const _)).and d)
  obtain ⟨L,l⟩ := replace M.omega ((V.root M).ord vb)
  have eq (i : N M) (q) (h : M.atPair L i.v q) : q = b i.v := by
    obtain ⟨x,_,e⟩ := (l _).mp h
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) e
    rfl
  obtain ⟨z,hz,hc,g⟩ := simultaneous_escape M L
    (fun i x y u v => (eq i x u).trans (eq i y v).symm)
  refine ⟨z,hz,hc,?_⟩
  intro i hi
  have a : b i.v = cls3 M z := by
    unfold b
    rw [asN_v]
    exact pick_spec ⟨hc,hi⟩ (fun q h => one i _ _ h.1 hc h.2 hi)
  exact g i ((l _).mpr ⟨_,i.ok,by rw [a]⟩)

end IU641.FO
