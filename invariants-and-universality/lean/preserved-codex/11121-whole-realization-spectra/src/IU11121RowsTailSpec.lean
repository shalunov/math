import IU11121RowsTailChoice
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

theorem tail_spec [Countable V.obj] (d : MeasuredIteration V Z J)
    (mk : V.mem k J) (hp : d.order.valid p)
    (h : TailRow V (tailEnv d E j f p) k n) :
    V.mem n d.names ∧ (∀ l, V.mem l J → V.mem k l → ∀ H B c e a b,
      V.atPair d.history l (stageRecord V H B c e a b) → V.mem n B) ∧
    (∀ u, Forcing.Prefix V.toSets p k u → ∀ G (g : Generic (d.stages k).forcing G),
      u ∈ G → AllowedAt (d.stages k) p k g (g.name n)) ∧
    ∀ a w t v l, V.atPair f a w → V.atPair w k (V.app w k) →
      Forcing.Prefix V.toSets w k t → Forcing.Refines (d.stages k).forcing v t →
      Forcing.Prefix V.toSets v j l → V.atPair E l a →
      ∀ G (g : Generic (d.stages k).forcing G), v ∈ G →
        HasEdge g.mem (g.name (d.stages k).relation) (g.name n) (g.name (V.app w k)) := by
  obtain ⟨H,S,c,e,a,b,R,u,row,req,pu,cmp,acc,below,read⟩ := h
  obtain ⟨P,pr⟩ := d.read _ mk
  obtain ⟨rfl,rfl,rfl,rfl⟩ := pr _ _ _ _ _ _ row
  have vu := (valid_prefix hp.1 mk pu).1
  refine ⟨cmp.fits d.room row,fun _ ml kl _ _ _ _ _ _ r => cmp.later d.run row ml kl r,?_,?_⟩
  · intro z pz G g zg
    obtain rfl := unique_prefix V.laws pu pz
    have sp : Supported V J p := hp.1.1
    exact ⟨(accepts_iff P vu).mp acc _ g zg,
      fun m => (below_iff P vu).mp (below _ (sp.at m)) _ g zg⟩
  intro a w t v l aw dw pt vt pl la G g vg
  have hit := (req v (V.app w k)).mpr ⟨w,a,l,t,aw,dw,pt,(P.edge _ _).mpr vt,pl,la⟩
  have eval := (below_iff P vt.1).mp (read _ _ hit) G g vg
  exact eval

end
end IU11121.Spectra.FreshRows
