import IU11121RowsCollectRead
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

theorem advance_prefix [Countable V.obj] (d : MeasuredIteration V Z J)
    (mi : V.mem i J) (next : V.mem (V.succ i) J)
    (P : Presentation (d.stages i).forcing)
    (cal : StageCalibration P κ (d.stages i).carrier (d.stages i).relation x y)
    (val : ∀ w, V.mem w B → d.order.valid w)
    (col : ProjectedColumn V B i T)
    (hq : d.order.valid q) (dq : Dom V.toSets q i)
    (pr : Forcing.Prefix V.toSets q i u) (pj : Forcing.Prefix V.toSets q (V.succ i) v)
    (same : ∀ G (g : Generic (d.stages i).forcing G), u ∈ G →
      g.name (V.app q i) = g.name n)
    (alts : PrefixAlternatives d i u F)
    (each : ∀ w, V.mem w F → ∀ t, Forcing.Prefix V.toSets w i t → LocalRead P κ t x y n T) :
    PrefixAlternatives d (V.succ i) v B := by
  intro l lv
  obtain ⟨r,rq,pl⟩ := lift_initial next hq pj lv
  obtain ⟨h,ph⟩ := prefix_exists V r i
  have hu := (rq.2.2.2 i mi h u ph pr).1
  obtain ⟨z,w,t,zh,mw,pt,zt⟩ := alts h hu
  obtain ⟨G,g,zg⟩ := generate _ zh.1
  have hg := g.weaker _ zg _ zh
  have rd := each w mw t pt G g (g.weaker _ zg _ zt)
  rw [← same G g (g.weaker _ hg _ hu)] at rd
  obtain ⟨s,b,sr,mb,sb⟩ := local_choice d mi next P cal val col rq dq ph g hg rd
  obtain ⟨a,pa⟩ := prefix_exists V s (V.succ i)
  obtain ⟨c,pc⟩ := prefix_exists V b (V.succ i)
  exact ⟨a,b,c,(sr.2.2.2 _ next a l pa pl).1,mb,pc,sb _ _ pa pc⟩

end
end IU11121.Spectra.FreshRows
