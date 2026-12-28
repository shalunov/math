import IU11121RowsMatrixGraph
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

theorem axis_slot (ax : Axis V K X Y v p) (mw : V.mem w X) (mi : V.mem i V.omega) :
    V.app (V.app p w) i = V.app w (V.ordered v i) := by
  obtain ⟨h,ln,e⟩ := ax
  exact (ln.view _ mw _ mi).trans (congrArg _ (e _ mi))

theorem axis_is_stream (sy : Space V V.omega Y) (ax : Axis V K X Y v p) (mw : V.mem w X) :
    V.Map (V.app p w) V.omega V.two := by
  obtain ⟨_,l,_⟩ := ax
  exact (sy _).mp (l.mp.2 _ mw).1

theorem joint_axes (sq : ProdSet V.toSets V.two V.omega K)
    (left : Axis V K X Y V.empty p) (right : Axis V K X Y V.one q)
    (ln : Lens V L Z K X h t) (ord : JointOrder V d f h)
    (sz : Space V L Z) (sy : Space V V.omega Y)
    (mw : V.mem w Z) (mu : V.Map u J V.two) (uw : V.sub u w)
    (my : V.Map y V.omega V.two) (code : JointCode V d C V.omega J x y w)
    (mf : V.Map f V.omega J) :
    (∀ i, V.mem i V.omega → V.app (V.app p (V.app t w)) i = V.app u (V.app f i)) ∧
      V.app q (V.app t w) = y := by
  have m := (ln.mp.2 _ mw).1
  constructor
  · intro i mi
    have a := (prod_mem sq).mpr ⟨(two_iff V.laws _).mpr (.inl rfl),mi⟩
    rw [axis_slot left m mi,ln.view _ mw _ a,(ord _ mi).1]
    exact map_at ((sz _).mp mw) (uw _ (mu.2 _ (mf.2 _ mi).1).2)
  apply V.map_ext (axis_is_stream sy right m) my
  intro i mi
  have a := (prod_mem sq).mpr ⟨(two_iff V.laws _).mpr (.inr rfl),mi⟩
  rw [axis_slot right m mi,ln.view _ mw _ a,(ord _ mi).2,code.2 _ mi]

theorem axis_reindex (bc : BaseChange V W ι) (mf : V.Map f V.omega J)
    (inj : V.InjOn f V.omega)
    {D₁ H₁ : W.obj} (sj : Space W (ι J) D₁) (sy : Space W W.omega H₁) :
    ∃ P, Lens W (ι J) D₁ W.omega H₁ (ι f) P ∧
      ∀ u z, V.Map u J V.two → V.Map z V.omega V.two →
      (∀ i, V.mem i V.omega → V.app z i = V.app u (V.app f i)) →
      W.app P (ι u) = ι z := by
  have mf' : W.Map (ι f) W.omega (ι J) := bc.omega ▸ bc.map mf
  have inj' : W.InjOn (ι f) W.omega := bc.omega ▸ bc.injOn mf inj
  obtain ⟨P,ln⟩ := lens_of sy sj mf' inj'
  refine ⟨P,ln,?_⟩
  intro u z mu mz read
  have w := (sj _).mpr (bc.bits mu)
  apply W.map_ext ((sy _).mp (ln.mp.2 _ w).1) (bc.stream mz)
  intro i mi
  obtain ⟨k,mk,rfl⟩ := bc.naturals mi
  rw [ln.view _ w _ ((bc.nat _).mpr mk),bc.app mf mk,bc.app mu (mf.2 _ mk).1,
    bc.app mz mk,read _ mk]

theorem read_inverse (bc : BaseChange V W ι) (of' : V.Onto f V.omega J)
    (mr : V.Map r J V.omega) (inv : ∀ i, V.mem i V.omega → V.app r (V.app f i) = i)
    (mu : V.Map u J V.two) (mz : V.Map z V.omega V.two)
    (eq : ∀ i, V.mem i V.omega → V.app z i = V.app u (V.app f i)) :
    ∀ t, W.mem t (ι J) → W.app (ι z) (W.app (ι r) t) = W.app (ι u) t := by
  intro t mt
  obtain ⟨s,ms,rfl⟩ := (bc.members _ _).mp mt
  obtain ⟨i,mi,rfl⟩ := of' _ ms
  rw [bc.app mr ms,bc.app mz (mr.2 _ ms).1,bc.app mu ms,inv _ mi,eq _ mi]

def OldGraph (V W : ZFCModel.{0}) (ι : V.obj → W.obj) (X b μ p q : V.obj)
    (c ν f : W.obj) :=
  ∀ H, V.sub H X → MeetsPositive V b μ H →
    ∀ B, IU11121.Positive W.toSets c ν B →
      ∃ w, V.mem w H ∧ W.mem (ι (V.app p w)) B ∧ W.app f (ι (V.app p w)) = ι (V.app q w)

end
end IU11121.Spectra.FreshRows
