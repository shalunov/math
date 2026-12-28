import IU13BNativeMSSelectorJoin

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def DefIncSelector (M : ZFCModel.{0}) (i f : M.obj) :=
  ∀ a b x y, M.mem b i → M.mem a b → M.atPair f a x → M.atPair f b y → M.mem x y

theorem def_inc_selector_iff {i j f : M.obj} (hi : M.mem i M.omega) (fm : M.Map f i j) :
    DefIncSelector M i f ↔ IncreasingSelector M i f := by
  constructor
  · intro h a b bi ab
    exact h _ _ _ _ bi ab (fm.2 _ (M.omega_ord.2.1 _ hi _ bi _ ab)).2 (fm.2 _ bi).2
  · intro h a b x y bi ab fx fy
    rw [←map_at fm fx,←map_at fm fy]
    exact h _ _ bi ab

def DefWordRead (M : ZFCModel.{0}) (i f t a : M.obj) :=
  ∀ u v b c, M.mem u i → M.atPair f u v → M.atPair t v b → M.atPair a u c → c = b

theorem def_word_read_iff {i j k f t a : M.obj}
    (fm : M.Map f i j) (tm : M.Map t j k) (am : M.Map a i k) :
    DefWordRead M i f t a ↔ WordReindex M i f t a := by
  constructor
  · intro h u ui
    have fu := fm.2 _ ui
    exact h _ _ _ _ ui fu.2 (tm.2 _ fu.1).2 (am.2 _ ui).2
  · intro h u v b c ui fv tb ac
    rw [←map_at fm fv] at tb
    rw [←map_at tm tb,←map_at am ac]
    exact h _ ui

def CoherentAt (M : ZFCModel.{0}) (ω k J n : M.obj) :=
  ∀ m f X Y p μ η, M.mem m ω → SupportMap M f m n → DefIncSelector M m f →
    SupportStock M n k X → SupportStock M m k Y → SupportMap M p X Y →
    (∀ t a, M.mem t X → M.atPair p t a → DefWordRead M m f t a) →
    M.atPair J n μ → M.atPair J m η →
    MeasuresBy M X Y μ η p

theorem coherent_at_consumer {k J n m f X Y p A : M.obj}
    (C : CoherentAt M M.omega k J n) (jm : M.Map J M.omega A) (nw : M.mem n M.omega)
    (mw : M.mem m M.omega) (fm : M.Map f m n) (inc : IncreasingSelector M m f)
    (hx : ∀ t, M.mem t X ↔ M.Map t n k) (hy : ∀ t, M.mem t Y ↔ M.Map t m k)
    (pm : M.Map p X Y) (read : ∀ t, M.mem t X → WordReindex M m f t (M.app p t)) :
    MeasuresBy M X Y (M.app J n) (M.app J m) p := by
  refine C _ _ _ _ _ _ _ mw (supportMap_iff.mpr fm) ((def_inc_selector_iff mw fm).mpr inc)
    (fun t => (hx t).trans supportMap_iff.symm) (fun t => (hy t).trans supportMap_iff.symm)
    (supportMap_iff.mpr pm) ?_ (jm.2 _ nw).2 (jm.2 _ mw).2
  intro t a tx pa
  rw [←map_at pm pa]
  exact (def_word_read_iff fm ((hx _).mp tx) ((hy _).mp (pm.2 _ tx).1)).mpr (read _ tx)

end IU13B1.Large
