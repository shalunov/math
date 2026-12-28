import IU11121RowsCoordinate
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

open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {P : Presentation O} {G₀ : Set V.obj}

variable {κ : Measured.Kind} {φ : Formula}
open IU11121.InternalTree
variable {c₀ e₀ a₀ b₀ c₁ e₁ a₁ b₁ h₀ h₁ B₀ B₁ : V.obj}
variable {ψ : Formula}

variable {st : V.obj → Forcing.Stage V.toSets}
variable {D₀ : MeasuredIteration V Z J}


theorem update_coordinate [Countable V.obj] (hp : D₀.order.valid p) (mi : V.mem i J)
    (pr : Forcing.Prefix V.toSets p i u)
    (valid : ∀ G (g : Generic (D₀.stages i).forcing G), u ∈ G →
      g.mem (g.name x) (g.name (D₀.stages i).carrier))
    (le : Dom V.toSets p i → ∀ G (g : Generic (D₀.stages i).forcing G), u ∈ G →
      HasEdge g.mem (g.name (D₀.stages i).relation) (g.name x) (g.name (V.app p i))) :
    ∃ s, Forcing.Refines D₀.order s p ∧ Dom V.toSets s i ∧ Forcing.Prefix V.toSets s i u ∧
      ∀ G (g : Generic (D₀.stages i).forcing G), u ∈ G → g.name (V.app s i) = g.name x := by
  obtain ⟨n,mn,later,v⟩ := D₀.representative mi x
  obtain ⟨s,ss,at',tail,dom⟩ := update_supported hp.1.1 mi n
  have pre := update_prefix pr tail
  have names (G) (g : Generic (D₀.stages i).forcing G) (m : u ∈ G) :
      g.name (V.app s i) = g.name x := by
    rw [ss.eval at']
    exact v G g (valid G g m)
  refine ⟨s,refine_by_actions hp ss dom ?_ ?_,⟨n,at'⟩,pre,names⟩
  · constructor
    · intro j a m
      by_cases ji : j = i
      · subst j
        rw [← ss.eval m,ss.eval at']
        exact mn
      exact hp.2 _ _ ((tail _ ji _).mp m)
    intro j mj H B c e a b row k y kj m
    by_cases eq : k = i
    · subst k
      rw [← ss.eval m,ss.eval at']
      exact later _ mj kj _ _ _ _ _ _ row
    exact (condition_bounds hp).2 j mj _ _ _ _ _ _ row k y kj ((tail k eq _).mp m)
  intro j mj r t sr pt l
  by_cases eq : j = i
  · subst j
    obtain rfl := unique_prefix V.laws sr pre
    constructor
    · intro _ G g m
      rw [names G g m]
      exact valid G g m
    intro d G g m
    rw [names G g m]
    exact le d G g m
  exact same_action hp.1 ss mj pt l (tail j eq)

theorem lift_and_set [Countable V.obj] (hp : D₀.order.valid p) (mi : V.mem i J)
    (pr : Forcing.Prefix V.toSets p i u)
    (ref : Forcing.Refines (D₀.stages i).forcing v u)
    (valid : ∀ G (g : Generic (D₀.stages i).forcing G), v ∈ G →
      g.mem (g.name x) (g.name (D₀.stages i).carrier))
    (le : Dom V.toSets p i → ∀ G (g : Generic (D₀.stages i).forcing G), v ∈ G →
      HasEdge g.mem (g.name (D₀.stages i).relation) (g.name x) (g.name (V.app p i))) :
    ∃ s, Forcing.Refines D₀.order s p ∧ Dom V.toSets s i ∧ Forcing.Prefix V.toSets s i v ∧
      ∀ G (g : Generic (D₀.stages i).forcing G), v ∈ G → g.name (V.app s i) = g.name x := by
  obtain ⟨H,B,c,e,a,b,row⟩ := D₀.run.records i mi
  obtain ⟨vr,_,ext⟩ := ((D₀.coherent mi row).2 _ _).mp ref
  have sp : Supported V J p := hp.1.1
  obtain ⟨t,st',pt,tail,dom⟩ := stage_splice sp vr.1.1 (D₀.ord.1 _ mi)
    (fun j m d => ext.1 _ ((prefix_dom pr).mpr ⟨d,m⟩))
  have tp : Forcing.Refines D₀.order t p := by
    apply refine_by_actions hp st' dom (splice_bounds mi hp ref.1 pt tail)
    intro j mj w y tw py l
    by_cases ji : V.mem j i
    · have sub := (ord_mem D₀.ord mi).1 _ ji
      have vw := same_prefix pt sub tw
      have uy := same_prefix pr sub py
      constructor
      · intro m
        have vd := (prefix_dom pt).mpr ⟨m,ji⟩
        rw [← st'.prefix_value pt vd]
        exact (valid_prefix vr.1 ji vw).2 vd
      intro m
      have ud := (prefix_dom pr).mpr ⟨m,ji⟩
      rw [← st'.prefix_value pt (ext.1 _ ud),← sp.prefix_value pr ud]
      exact (ext.2 j ji w y vw uy).2 ud
    exact same_action hp.1 st' mj py l (tail _ ji)
  obtain ⟨s,hst,k⟩ := update_coordinate tp.1 mi pt valid (by
    rintro ⟨y,my⟩
    have h := (tail i (not_self V i) y).mp my
    rw [st'.eval my,← sp.eval h]
    exact le ⟨_,h⟩)
  exact ⟨s,hst.trans tp,k⟩

end
end IU11121.Spectra.FreshRows
