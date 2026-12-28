import IU13BRunAppear

namespace IU13B1.RealRun
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b c f i j k χ x y z : V.obj}
variable {E F R L P N D Q p q r d s t u v w n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000


def ListAt (sys : System V P L T D φ ψ)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    (Y R : V.obj) (Z : (extension M g).obj) :=
  let E := extension M g
  let v := checkInclusion M g
  StageList E (v.j (V.power Y)) (v.j R) (filterObj M g) Z

theorem entries {E : ZFCModel.{0}} {Z U Y R H : E.obj}
    (m : E.Map Z E.omegaTwo U) (l : StageList E Y R H Z) :
    output E E.omegaTwo E.omegaOne E.omega Z := by
  obtain ⟨S,h⟩ := E.map_space E.omegaOne (C E)
  exact ⟨S,h,m.1,fun _ i => ⟨(h _).mpr (l _ i).1,(m.2 _ i).2⟩⟩

theorem all_rows (sys : System V P L T D φ ψ)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    (r : CutsAt V P R) (t : V.Product V.omega P Y) (a₀ : V.mem a V.omegaTwo)
    (cf : V.Cofinality V.omegaOne a) (c : Cut V P a Q)
    (N : Presentation (internalOrder (cut_order sys.iter.orderOn c)))
    (h : Generic (internalOrder (cut_order sys.iter.orderOn c)) (segment V G Q))
    (j : Inclusion (extension N h) (extension M g))
    (k : ∀ z, j.j ((checkInclusion N h).j z) = (checkInclusion M g).j z)
    {Z U : (extension M g).obj} (m : (extension M g).Map Z (extension M g).omegaTwo U)
    (l : ListAt sys M g Y R Z) (two : (checkInclusion M g).j V.omegaTwo = (extension M g).omegaTwo) :
    RowsAt j Z ((checkInclusion M g).j a) := by
  let e := checkInclusion M g
  have small (b) (u : V.mem b a) : (extension M g).mem (e.j b) (extension M g).omegaTwo :=
    two ▸ (e.mem _ _).mpr (V.laws.omegaTwo_spec.1.1.1 _ a₀ _ u)
  intro x
  constructor
  · rintro ⟨b,i,z,f,w,d⟩
    obtain ⟨b,u,rfl⟩ := (e.members _ _).mp z
    have s := l _ (small _ u)
    rw [←map_at m w] at d
    have y := pair_domain s.1 d
    have v := (s.2 _ y.2).mpr ⟨i,y.1,d⟩
    have b' := appearance_mono sys M g r t a₀ u v
    exact (j.members _ _).mp ((stage_image sys.iter.orderOn M g r t a₀ c N h j k x).mp b')
  rintro ⟨w,d,rfl⟩
  obtain ⟨b,u,f⟩ := earlier sys M g r t a₀ cf c N h j k d
  obtain ⟨i,_,p⟩ := ((l _ (small _ u)).2 _ (real_image j d)).mp (f b u (refl _))
  exact ⟨_,i,(e.mem _ _).mpr u,_,(m.2 _ (small _ u)).2,p⟩

end IU13B1.RealRun
