import IU13BGroundModel

namespace IU13B1.Prepare
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU11121.Forcing IU11121.Extension
open IU13B.ModelBT.Line.Lz IU13B1.Large
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A D X T C R S Q U Y H V F B I W K Z i j n f d p q x y a b : M.obj}
set_option maxHeartbeats 1300000

/-! Collapse the old continuum by countable partial assignments from
the actual first uncountable ordinal. Every size and domain is internal. -/
def Cond (M : ZFCModel.{0}) (o I p : M.obj) :=
  M.sub p I ∧ M.AtMost p o ∧ ∀ i x y, M.atPair p i x → M.atPair p i y → x = y

def order (M : ZFCModel.{0}) (I : M.obj) : IU11121.Forcing.Order M.toSets where
  valid := Cond M M.omega I
  below := fun q p => M.sub p q
  refl := fun _ _ _ h => h
  trans := fun _ _ _ s t z h => s z (t z h)

theorem present (M : ZFCModel.{0}) (I : M.obj) : Nonempty (Presentation (order M I)) := by
  obtain ⟨C,c⟩ := M.cut (M.power I) (M.env M.omega)
    (fun s => M.AtMost (s 0) (s 1) ∧ ∀ i x y, M.atPair (s 0) i x → M.atPair (s 0) i y → x = y)
    (by sets16410)
  have v (p) : M.mem p C ↔ Cond M M.omega I p :=
    (c p).trans (and_congr (M.laws.power_spec I p) Iff.rfl)
  obtain ⟨E,r⟩ := M.relate C C (M.env C) (fun s => M.sub (s 1) (s 0)) (by int16410)
  change M.Rel C C E (fun q p => M.sub p q) at r
  refine ⟨C,E,v,fun p q => ?_⟩
  constructor
  · intro w
    obtain ⟨u,t,b,d,e⟩ := r.1 _ w
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    exact ⟨(v _).mp b,(v _).mp d,(r.2 _ _ b d).mp w⟩
  exact fun h => (r.2 _ _ ((v _).mpr h.1) ((v _).mpr h.2.1)).mpr h.2.2

theorem empty_condition (M : ZFCModel.{0}) (I : M.obj) : Cond M M.omega I M.empty :=
  ⟨fun _ h => (M.laws.empty_spec _ h).elim,small_one (x := I) (fun _ h =>
    (M.laws.empty_spec _ h).elim),fun _ _ _ h => (M.laws.empty_spec _ h).elim⟩

theorem put (h : Cond M M.omega I p) (u : M.mem (M.ordered i x) I)
    (a : ∀ y, ¬M.atPair p i y) :
    ∃ q, Cond M M.omega I q ∧ M.sub p q ∧ M.atPair q i x := by
  obtain ⟨q,m,s⟩ := small_add h.2.1 (M.ordered i x)
  refine ⟨q,⟨fun _ t => ((s _).mp t).elim (h.1 _) (fun l => l.symm ▸ u),m,?_⟩,
    fun _ t => (s _).mpr (.inl t),(s _).mpr (.inr rfl)⟩
  intro j y z v w
  rcases (s _).mp v with c|c <;> rcases (s _).mp w with d|d
  · exact h.2.2 _ _ _ c d
  · obtain ⟨rfl,_⟩ := ordered_inj (M := M) d
    exact (a y c).elim
  · obtain ⟨rfl,_⟩ := ordered_inj (M := M) c
    exact (a z d).elim
  exact (ordered_inj (M := M) (c.trans d.symm)).2

theorem unused (h : Cond M M.omega I p) : ∃ i, M.mem i M.omegaOne ∧ ∀ y, ¬M.atPair p i y := by
  obtain ⟨r,v⟩ := M.relate M.omegaOne p (M.env p)
    (fun s => ∃ y, s 1 = M.ordered (s 0) y) (by int16410)
  change M.Rel M.omegaOne p r (fun i t => ∃ y, t = M.ordered i y) at v
  apply Classical.byContradiction
  intro bad
  apply smaller M.laws.omegaOne_spec.1 M.laws.omegaOne_spec.2.1
  refine ZFCModel.trans (disjoint_codes v ?_ ?_) h.2.1
  · intro i hi
    apply Classical.byContradiction
    intro no
    exact bad ⟨i,hi,fun y t => no ⟨_,t,y,rfl⟩⟩
  rintro i j z _ _ _ ⟨_,b⟩ ⟨_,c⟩
  exact (ordered_inj (M := M) (b.symm.trans c)).1

theorem add_value (pr : M.Product M.omegaOne (M.power M.omega) I)
    (h : Cond M M.omega I p) (hx : M.mem x (M.power M.omega)) :
    ∃ q, Cond M M.omega I q ∧ M.sub p q ∧ ∃ i, M.mem i M.omegaOne ∧ M.atPair q i x := by
  obtain ⟨i,hi,a⟩ := unused h
  obtain ⟨q,b,v,t⟩ := put h ((pr _).mpr ⟨i,x,hi,hx,rfl⟩) a
  exact ⟨q,b,v,i,hi,t⟩

end IU13B1.Prepare
