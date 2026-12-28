import ExponentsFaithful1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E u w z n m d e : V.obj}
namespace Exponents
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' : Point G} {i' j' k' l' : V.N}
variable {R' S' : Point G → Point H → Prop} {u' v' z' : Point H}
variable {base valid clean : Point G → Point H → Prop}
variable {D' : Tree V} {T' : Circle V} {C' : Cube T'.G D'.nodes} {L' : Paths G}

def trivialGraph (x : Point G) (y : Point H) := x = 1 ∧ y = 1
def reflects (x : Point G) (y : Point H) := y = 1 → x = 1

theorem trivialD : Formula (trivialGraph (G:=G) (H:=H)) :=
  fun a b => (IU16410.DP.eqG a (DG.const _ _)).both (IU16410.DP.eqG b (DG.const _ _))

theorem reflectsD : Formula (reflects (G:=G) (H:=H)) :=
  fun a b => (IU16410.DP.eqG b (DG.const _ _)).imp (IU16410.DP.eqG a (DG.const _ _))

theorem initial (L : Paths G) (C : Cube T'.G D'.nodes) :
    Good trivialGraph reflects (Quiet L C) trivialGraph := by
  refine ⟨⟨⟨rfl,rfl⟩,?_,?_⟩,fun _ h => h.2,fun _ _ e => e,fun _ _ e _ => e.1,?_⟩
  · rintro _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
    exact ⟨mul_one _,mul_one _⟩
  · rintro _ _ ⟨rfl,rfl⟩
    exact ⟨inv_one,inv_one⟩
  rintro _ _ ⟨_,rfl⟩ z _
  exact Quiet.one _ _ z

theorem Cube.universal (C : Cube T'.G D'.nodes) (g : Abelian G) (L : Paths G) :
    ∃ f, IU16410.Embedding G C.H f := by
  obtain ⟨R,d,⟨p,s,i,j,r⟩,u⟩ := maximum_graph trivialD reflectsD (quietD L C) (initial L C)
  have w : Single (fun y x => R x y) := fun x h => j x _ h rfl
  have a (x : Point G) : Defined R x := by
    by_contra b
    obtain ⟨y,t,m,n,e⟩ := inserted d p s g w r b
    refine b ⟨y,u _ (Adjoin.formula d x y) ⟨t,m,fun _ _ l => Adjoin.le _ _ (i _ _ l),?_,e⟩
      (fun _ _ l => Adjoin.le _ _ l) _ _ (Adjoin.new p x y)⟩
    rintro a _ h rfl
    exact n a h
  obtain ⟨f,h,_⟩ := p.inject d s w a
  exact ⟨f,h⟩

theorem Cube.bound (C : Cube T'.G D'.nodes) :
    V.AtMost C.H.carrier (V.power V.omega) := by
  apply IU16410.ZFCModel.trans _ (power_mono
    (product_low (cross_spec V _ _) (omegaInf V) D'.small T'.count))
  apply sub_bound
  intro x a
  have m := (C.carrier _).mp a
  apply (V.laws.power_spec _ _).mpr
  intro t b
  obtain ⟨u,l,rfl⟩ := m.1 _ b
  exact pair_mem l (m.2 _ l).1

theorem Cube.embed (C : Cube T'.G D'.nodes) (g : Abelian G)
    (s : V.AtMost G.carrier (V.power V.omega)) :
    ∃ f, IU16410.Embedding G C.H f := by
  obtain ⟨f,m,j⟩ := s
  exact C.universal g ⟨f,m,j⟩

theorem universal_divisible (V : ZFCModel.{0}) :
    ∃ H : GroupCode V, Abelian H ∧ Divisible H ∧ V.AtMost H.carrier (V.power V.omega) ∧
      ∀ G : GroupCode V, Abelian G → V.AtMost G.carrier (V.power V.omega) →
        ∃ f, IU16410.Embedding G H f := by
  obtain ⟨D⟩ := tree V
  obtain ⟨T⟩ := circle V
  obtain ⟨C⟩ := cube T.swap D.nodes
  exact ⟨C.H,C.swap,C.divisible T.divisible,C.bound,fun _ => C.embed⟩

theorem universal_at_lambda (s : ScaleAt V T) :
    ∃ H : GroupCode V, Abelian H ∧ Divisible H ∧ V.AtMost H.carrier V.omegaTwo ∧
      ∀ G : GroupCode V, Abelian G → V.AtMost G.carrier V.omegaTwo →
        ∃ f, IU16410.Embedding G H f := by
  obtain ⟨H,h,d,v,w⟩ := universal_divisible V
  exact ⟨H,h,d,IU16410.ZFCModel.trans v (IU16410.small_of_equinum s.2.1),
    fun G g a => w G g (IU16410.ZFCModel.trans a (sym_bound s.2.1))⟩

end Exponents
end Interval
end IU1636.Relative
