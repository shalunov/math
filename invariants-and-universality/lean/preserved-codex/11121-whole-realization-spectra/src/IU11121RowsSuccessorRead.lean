import IU11121RowsPreserveFull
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
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

variable {P : Presentation O} {τ : V.obj}

variable {L₀ L₁ Y₀ Y₁ : V.obj}

variable {mi : V.mem i J} {Q₀ : Presentation (D₀.stages i).forcing}

variable {R₀ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → Prop}

variable {R₁ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → M.obj → Prop}

variable {G' : Set V.obj} {U₃ X₃ Y₃ F₃ : W.obj}

variable [Countable V.obj] {gen : Generic D₀.order G₀}

variable {mk : V.mem k J}

theorem successor_read (gen : Generic D₀.order G₀) (mi : V.mem i J)
    (ms : V.mem (V.succ i) J) (P : Presentation (D₀.stages i).forcing)
    (g : Generic (D₀.stages i).forcing (PrefixFilter D₀ G₀ i))
    (hp : (D₀.stages (V.succ i)).forcing.valid p)
    (pu : Forcing.Prefix V.toSets p i u) :
    p ∈ PrefixFilter D₀ G₀ (V.succ i) ↔
      u ∈ PrefixFilter D₀ G₀ i ∧ (Dom V.toSets p i →
        g.name (V.app p i) ∈ CoordinateFilter D₀ G₀ i g) := by
  obtain ⟨vp,sp⟩ := initial_inclusion D₀ ms hp
  rw [prefix_equiv gen ms vp (fun _ d => sp.dom d)]
  constructor
  · intro gp
    refine ⟨prefix_in gen mi gp pu,?_⟩
    intro d
    have m := coordinate_value gen mi g gp d
    obtain ⟨M,_,_,_,_,_,car,ed⟩ := D₀.meanings _ mi _ g
    exact ⟨p,gp,d,(ed _ _).mpr ⟨(car _).mp m,(car _).mp m,InternalTree.refl M.toSets _⟩⟩
  rintro ⟨gu,act⟩
  by_cases di : Dom V.toSets p i
  case neg =>
    apply (prefix_equiv gen mi vp (fun _ d => ((V.mem_succ _ _).mp (sp.dom d)).resolve_right
      (fun e => di (e ▸ d)))).mp
    have se : Supported V i p := by
      obtain ⟨s,t,sub,h,m⟩ := sp
      exact ⟨s,t,fun _ a => ((V.mem_succ _ _).mp (sub _ a)).resolve_right
        (fun e => di (e ▸ (show Dom V.toSets p _ from ⟨_,(m.2 _ a).2⟩))),h,m⟩
    rw [unique_prefix V.laws se.full pu]
    exact gu
  obtain ⟨a,ga,da,ea⟩ := act di
  obtain ⟨r,gr,edge⟩ := edge_nearby P g ea
  have view := visible_all gen mi
  obtain ⟨b,gb,ba,bu⟩ := gen.directed _ ga _ (view.prior gu)
  obtain ⟨s,gs,sb,sr⟩ := gen.directed _ gb _ (view.prior gr)
  have sa := sb.trans ba
  have su := sb.trans bu
  have vs := gen.valid _ gs
  have dom (j) (dj : Dom V.toSets p j) : Dom V.toSets s j := by
    rcases (V.mem_succ _ _).mp (sp.dom dj) with m|rfl
    · exact su.2.2.1 _ ((prefix_dom pu).mpr ⟨dj,m⟩)
    exact sa.2.2.1 _ da
  apply gen.weaker _ gs _
  refine refine_by_actions vp vs.1.1 dom (condition_bounds vs) ?_
  intro j mj w t sw pt _
  refine ⟨(valid_prefix vs.1 mj sw).2,?_⟩
  intro dj
  rcases (V.mem_succ _ _).mp (sp.dom dj) with m|eq
  · have ut := same_prefix pu ((ord_mem D₀.ord mi).1 _ m) pt
    rw [← sp.prefix_value pu ((prefix_dom pu).mpr ⟨dj,m⟩)]
    exact (su.2.2.2 j mj w t sw ut).2 ((prefix_dom pu).mpr ⟨dj,m⟩)
  subst j
  intro G g' gw
  have vr := (initial_inclusion D₀ mi (g.valid _ gr)).2
  have e := edge G g' (g'.weaker _ gw _ (sr.2.2.2 i mi w r sw vr.full).1)
  obtain ⟨v,av⟩ := prefix_exists V a i
  have e' := (sa.2.2.2 i mi w v sw av).2 da _ g' gw
  obtain ⟨M,_,_,_,_,_,_,ed⟩ := D₀.meanings _ mi _ g'
  have E := (ed _ _).mp e
  have E' := (ed _ _).mp e'
  exact (ed _ _).mpr ⟨E'.1,E.2.1,InternalTree.trans M.toSets E'.2.2 E.2.2⟩

end
end IU11121.Spectra.FreshRows
