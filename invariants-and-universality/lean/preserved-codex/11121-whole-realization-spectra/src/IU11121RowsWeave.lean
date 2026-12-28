import IU11121RowsRankReader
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

def Weave (V : ZFCModel.{0}) (x y w : V.obj) :=
  ∀ i, V.mem i V.omega → V.app w (V.ordered V.empty i) = V.app x i ∧
    V.app w (V.ordered V.one i) = V.app y i

theorem weave (std : StandardApp V) (sq : ProdSet V.toSets V.two V.omega K)
    (mx : V.Map x V.omega V.two) (my : V.Map y V.omega V.two) :
    ∃ w, V.Map w K V.two ∧ Weave V x y w := by
  obtain ⟨r,rd⟩ := V.relate K V.two (push V.empty (push V.one (push x (V.env y))))
    (fun z => ∃ i, (z 0 = V.ordered (z 2) i ∧ z 1 = V.app (z 4) i) ∨
      (z 0 = V.ordered (z 3) i ∧ z 1 = V.app (z 5) i)) (by solveTree11121 std)
  obtain ⟨w,mw,ev⟩ := select rd (by
    intro k mk
    obtain ⟨i,mi,rfl|rfl⟩ := two_slots sq mk
    · exact ⟨_,(mx.2 _ mi).1,i,.inl ⟨rfl,rfl⟩⟩
    exact ⟨_,(my.2 _ mi).1,i,.inr ⟨rfl,rfl⟩⟩)
  refine ⟨w,mw,?_⟩
  intro i mi
  constructor
  · obtain ⟨j,⟨e,k⟩|⟨e,_⟩⟩ := ev _ ((prod_mem sq).mpr ⟨(two_iff V.laws _).mpr (.inl rfl),mi⟩)
    · obtain ⟨_,rfl⟩ := ordered_inj (M:=V) e
      exact k
    exact ((one_ne V.laws) (ordered_inj (M:=V) e).1.symm).elim
  obtain ⟨j,⟨e,_⟩|⟨e,k⟩⟩ := ev _ ((prod_mem sq).mpr ⟨(two_iff V.laws _).mpr (.inr rfl),mi⟩)
  · exact ((one_ne V.laws) (ordered_inj (M:=V) e).1).elim
  obtain ⟨_,rfl⟩ := ordered_inj (M:=V) e
  exact k

theorem weave_equal (sq : ProdSet V.toSets V.two V.omega K) (sx : Space V K X)
    (left : Axis V K X Y V.empty p) (right : Axis V K X Y V.one q)
    (mu : V.mem u X) (mw : V.mem w X) (eq : Weave V (V.app p w) (V.app q w) u) : u = w := by
  apply V.map_ext ((sx _).mp mu) ((sx _).mp mw)
  intro k mk
  obtain ⟨i,mi,rfl|rfl⟩ := two_slots sq mk
  · exact (eq _ mi).1.trans (axis_slot left mw mi)
  exact (eq _ mi).2.trans (axis_slot right mw mi)

theorem mapped_slot (alg : Algebra V V.omega Y c) (sp : Space V K X)
    (mf : Meas V.toSets S d Y c f) (mh : V.Map h S X)
    (mi : V.mem i V.omega) (mk : V.mem k K)
    (eq : ∀ t, V.mem t S → V.app (V.app h t) k = V.app (V.app f t) i) :
    IU11122.Observed V S d (fun t => V.atPair (V.app h t) k V.one) := by
  obtain ⟨A,ma,re⟩ := bit_meas alg mi ((two_iff V.laws _).mpr (.inr rfl))
  obtain ⟨B,mb,pre⟩ := mf.2 _ ma
  refine ⟨B,mb,?_⟩
  intro t mt
  change V.mem t B ↔ V.atPair (V.app h t) k V.one
  rw [pre,and_iff_right mt,re,and_iff_right (mf.1.2 _ mt).1,
    ← binary_value ((sp _).mp (mh.2 _ mt).1) mk,eq _ mt]

theorem weave_map (std : StandardApp V) (sq : ProdSet V.toSets V.two V.omega K)
    (alg : Algebra V V.omega Y c) (joint : Algebra V K X b) (sig : Sigma V.toSets S d)
    (mf : Meas V.toSets S d Y c f) (mg : Meas V.toSets S d Y c g) :
    ∃ h, Meas V.toSets S d X b h ∧ ∀ z, V.mem z S → Weave V (V.app f z) (V.app g z) (V.app h z) := by
  obtain ⟨r,rd⟩ := V.relate S X (push V.omega (push V.empty (push V.one (push f (V.env g)))))
    (fun z => ∀ i, V.mem i (z 2) →
      V.app (z 1) (V.ordered (z 3) i) = V.app (V.app (z 5) (z 0)) i ∧
      V.app (z 1) (V.ordered (z 4) i) = V.app (V.app (z 6) (z 0)) i) (by solveTree11121 std)
  obtain ⟨h,mh,ev⟩ := select rd (by
    intro z mz
    obtain ⟨w,mw,hit⟩ := weave std sq ((alg.1 _).mp (mf.1.2 _ mz).1) ((alg.1 _).mp (mg.1.2 _ mz).1)
    exact ⟨w,(joint.1 _).mpr mw,hit⟩)
  have en : IU11122.Enumerated V K := onto_of_small (pair_map sq)
    ⟨_,(prod_mem sq).mpr ⟨(two_iff V.laws _).mpr (.inl rfl),V.laws.infinity.1.1⟩⟩
  refine ⟨h,bit_observation sig joint en mh ?_,ev⟩
  intro k mk
  obtain ⟨i,mi,rfl|rfl⟩ := two_slots sq mk
  · exact mapped_slot alg joint.1 mf mh mi mk (fun _ m => (ev _ m _ mi).1)
  exact mapped_slot alg joint.1 mg mh mi mk (fun _ m => (ev _ m _ mi).2)

end
end IU11121.Spectra.FreshRows
