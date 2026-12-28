import IU11121RowsDenseCylinder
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

theorem table_hull (sp : Space V J Z) (sub : V.sub S Z)
    (kj : V.sub K J) (tab : Table V K S A) :
    ∃ U, V.sub U Z ∧ V.sub S U ∧ Controls V Z U K ∧ Table V K U A := by
  obtain ⟨U,rd⟩ := V.cut Z (V.env A) (fun z => ∃ t, V.mem t (z 1) ∧ V.sub t (z 0)) (by sets16410)
  have uz : V.sub U Z := fun _ m => ((rd _).mp m).1
  have su : V.sub S U := by
    intro x mx
    obtain ⟨t,mt,tx⟩ := restricted ((sp _).mp (sub _ mx)) kj
    exact (rd _).mpr ⟨sub _ mx,t,(tab _).mpr ⟨mt,x,mx,tx⟩,tx⟩
  have move (x y) (my : V.mem y Z) (eq : ∀ i v, V.mem i K → (V.atPair x i v ↔ V.atPair y i v))
      (mx : V.mem x U) : V.mem y U := by
    obtain ⟨_,t,mt,tx⟩ := (rd _).mp mx
    refine (rd _).mpr ⟨my,t,mt,?_⟩
    intro z mz
    obtain ⟨i,mi,rfl⟩ := ((tab _).mp mt).1.1 _ mz
    exact (eq _ _ mi).mp (tx _ mz)
  refine ⟨U,uz,su,fun x y mx my eq => ⟨move _ _ my eq,move _ _ mx (fun _ _ m => (eq _ _ m).symm)⟩,?_⟩
  intro t
  constructor
  · intro m
    obtain ⟨mt,x,mx,tx⟩ := (tab _).mp m
    exact ⟨mt,x,su _ mx,tx⟩
  rintro ⟨mt,x,mx,tx⟩
  obtain ⟨zx,w,mw,wx⟩ := (rd _).mp mx
  exact (sub_unique ((tab _).mp mw).1 mt ((sp _).mp zx) wx tx) ▸ mw

theorem half_table (P : Data V J Z b c g μ) (ma : V.mem A b)
    (fin : FiniteSubset V.toSets K J) (md : V.mem D b) (cd : Controls V Z D K)
    (more : MoreInside V μ A D) (cap : Intersection V.toSets D A S)
    (t₁ : Table V K D X) (t₂ : Table V K S Y) :
    number V X ≤ 2 * number V Y := by
  obtain ⟨s,t,ds,dt,no⟩ := more
  obtain rfl := V.laws.ext s S fun _ => (ds _).trans (cap _).symm
  have ms := P.cap md ma ds
  have mt := P.diff md ma dt
  obtain ⟨U,uz,su,cu,tu⟩ := table_hull P.alg.1 (P.sub ms) fin.1 t₂
  have fu := (P.led.1 _).mpr ⟨uz,K,fin,cu⟩
  have fd := (P.led.1 _).mpr ⟨P.sub md,K,fin,cd⟩
  obtain ⟨F,bits⟩ := V.map_space K V.two
  have fp := space_pos fin.2 bits
  have wy := value P.alg.1 P.led uz fin cu tu bits
  have wx := value P.alg.1 P.led (P.sub md) fin cd t₁ bits
  rw [← P.same fu] at wy
  rw [← P.same fd] at wx
  let a : Amount V := ⟨_,P.cut ms⟩
  let b' : Amount V := ⟨_,P.cut mt⟩
  let u : Amount V := ⟨_,P.cut (P.field fu)⟩
  let d' : Amount V := ⟨_,P.cut md⟩
  have sum : a + b' = d' := (amount_read a b' d').mp
    (P.additive ms mt (fun _ m h => ((dt _).mp h).2 ((ds _).mp m).2) (pieces_union ds dt))
  have le : a ≤ u := P.mono ms (P.field fu) su
  by_contra bad
  have rev := le_of_not_ge bad
  rw [two_mul] at rev
  obtain ⟨z,wz⟩ := low_set (number V Y + number V Y) (number V F)
  let c' : Amount V := ⟨z,weight_cut fp wz⟩
  have twice := (amount_read u u c').mp (weight_add fp wy wy wz)
  have small : c' ≤ d' := weight_mono rev fp wz wx
  have aa : a + a ≤ a + b' := (add_le_add le le).trans (twice.le.trans (small.trans sum.ge))
  exact no (show a ≤ b' from le_of_add_le_add_left aa)

end
end IU11121.Spectra.FreshRows
