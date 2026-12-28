import IU11121RowsTailRequests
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

theorem compatible_request [Countable V.obj] (d : MeasuredIteration V Z J)
    (mj : V.mem j J) (mk : V.mem k J) (sub : V.sub j k)
    (P : Presentation (d.stages j).forcing) (Q₀ : Presentation (d.stages k).forcing)
    (mf : V.Map f A B) (anti : ApartConditions V P.edges A)
    (valid : ∀ w, V.mem w B → d.order.valid w)
    (dem : Requests V P.edges j Q₀.edges k f R)
    (vx : V.atPair R v x) (wy : V.atPair R w y)
    (zv : Forcing.Refines (d.stages k).forcing z v)
    (zw : Forcing.Refines (d.stages k).forcing z w) : x = y := by
  obtain ⟨r,a,b,t,ar,rx,_,_,vb,ba⟩ := (dem _ _).mp vx
  obtain ⟨s,c,e,u,cs,sy,_,_,we,ec⟩ := (dem _ _).mp wy
  obtain ⟨o,po⟩ := prefix_exists V z j
  have oa := (prefix_descends d mj mk sub zv po vb).trans ((P.edge _ _).mp ba)
  have oc := (prefix_descends d mj mk sub zw po we).trans ((P.edge _ _).mp ec)
  have ma := (pair_domain mf ar).1
  obtain rfl := anti _ _ _ ma (pair_domain mf cs).1 ((P.edge _ _).mpr oa) ((P.edge _ _).mpr oc)
  obtain rfl := map_at mf ar
  obtain rfl := map_at mf cs
  have sr : Supported V J (V.app f a) := (valid _ (mf.2 _ ma).1).1.1
  exact (sr.eval rx).symm.trans (sr.eval sy)

theorem requested_action (d : MeasuredIteration V Z J) (mk : V.mem k J)
    (Q₀ : Presentation (d.stages k).forcing) (mf : V.Map f A B)
    (le : ∀ w, V.mem w B → Forcing.Refines d.order w p)
    (pre : Forcing.Prefix V.toSets p k u)
    (dem : Requests V E j Q₀.edges k f R) (vx : V.atPair R v x) :
    Forcing.Refines (d.stages k).forcing v u ∧
      ∀ G (g : Generic (d.stages k).forcing G), v ∈ G →
        AllowedAt (d.stages k) p k g (g.name x) := by
  obtain ⟨w,a,b,t,aw,wx,pt,vt,_⟩ := (dem _ _).mp vx
  have mw := (mf.2 _ (pair_domain mf aw).1).1
  rw [map_at mf aw] at mw
  have wp := le w mw
  have sw : Supported V J w := wp.1.1.1
  have ref := (Q₀.edge _ _).mp vt
  obtain ⟨tu,h⟩ := wp.2.2.2 k mk t u pt pre
  refine ⟨ref.trans tu,?_⟩
  intro G g vg
  have tg := g.weaker _ vg _ ref
  rw [← sw.eval wx]
  exact ⟨(valid_prefix wp.1.1 mk pt).2 ⟨_,wx⟩ _ g tg,fun m => h m _ g tg⟩

theorem available_action [Countable V.obj] (d : MeasuredIteration V Z J) (mk : V.mem k J)
    (hp : d.order.valid p) (pre : Forcing.Prefix V.toSets p k u)
    (g : Generic (d.stages k).forcing G₀) (ug : u ∈ G₀) :
    ∃ y, AllowedAt (d.stages k) p k g y := by
  by_cases h : Dom V.toSets p k
  · have m := (valid_prefix hp.1 mk pre).2 h _ g ug
    exact ⟨_,m,fun _ => (d.stages k).reflexive _ g _ m⟩
  obtain ⟨P,sem⟩ := coordinate_data d mk
  obtain ⟨Φ,N,sc,car,_⟩ := sem _ g
  obtain ⟨q,cq,_⟩ := full_condition (normalized P g) (Forcing.kind V.toSets Z k) sc
  exact ⟨q,(car _).mpr cq,fun m => (h m).elim⟩

end
end IU11121.Spectra.FreshRows
