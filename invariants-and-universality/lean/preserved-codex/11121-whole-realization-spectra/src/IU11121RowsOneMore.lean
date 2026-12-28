import IU11121RowsTailAmalgamation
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

theorem next_extension [Countable V.obj] (d : MeasuredIteration V Z J)
    (mi : V.mem i J) (next : V.mem (V.succ i) J)
    (hs : d.order.valid s) (hw : d.order.valid w)
    (ps : Forcing.Prefix V.toSets s i u) (pw : Forcing.Prefix V.toSets w i v)
    (le : Forcing.Refines (d.stages i).forcing u v)
    (ds : Dom V.toSets s i)
    (step : ∀ G (g : Generic (d.stages i).forcing G), u ∈ G →
      HasEdge g.mem (g.name (d.stages i).relation) (g.name (V.app s i)) (g.name (V.app w i))) :
    PrefixStep V d.stages (V.succ i) s w := by
  intro r q pr pq
  obtain ⟨H,B,c,e,a,b,row⟩ := d.run.records _ next
  obtain ⟨T,Y,c',e',a',b',row'⟩ := d.run.records _ mi
  have cv := d.coherent next row
  have uv := ((d.coherent mi row').2 _ _).mp le
  have ss : Supported V J s := hs.1.1
  have sw : Supported V J w := hw.1.1
  refine (cv.2 _ _).mpr ⟨(cv.1 _).mp (valid_prefix hs.1 next pr).1,
    (cv.1 _).mp (valid_prefix hw.1 next pq).1,?_,?_⟩
  · intro k m
    obtain ⟨kw,ks⟩ := (prefix_dom pq).mp m
    refine (prefix_dom pr).mpr ⟨?_,ks⟩
    rcases (V.mem_succ _ _).mp ks with ki|rfl
    · exact ((prefix_dom ps).mp (uv.2.2.1 _ ((prefix_dom pw).mpr ⟨kw,ki⟩))).1
    exact ds
  intro k ks x y rx qy
  have sx := prefix_cut pr rx ((ord_mem d.ord next).1 _ ks)
  have wy := prefix_cut pq qy ((ord_mem d.ord next).1 _ ks)
  rcases (V.mem_succ _ _).mp ks with ki|rfl
  · obtain ⟨xy,edge⟩ := uv.2.2.2 _ ki x y
      (same_prefix ps ((ord_mem d.ord mi).1 _ ki) sx)
      (same_prefix pw ((ord_mem d.ord mi).1 _ ki) wy)
    refine ⟨xy,?_⟩
    intro m
    have dv := (prefix_dom pw).mpr ⟨((prefix_dom pq).mp m).1,ki⟩
    have du := uv.2.2.1 _ dv
    have dr := (prefix_dom pr).mpr ⟨((prefix_dom ps).mp du).1,ks⟩
    have act := edge dv
    rw [ss.prefix_value ps du,sw.prefix_value pw dv] at act
    rw [ss.prefix_value pr dr,sw.prefix_value pq m]
    exact act
  obtain rfl := unique_prefix V.laws ps sx
  obtain rfl := unique_prefix V.laws pw wy
  refine ⟨le,?_⟩
  intro m
  rw [ss.prefix_value pr ((prefix_dom pr).mpr ⟨ds,ks⟩),sw.prefix_value pq m]
  exact step

end
end IU11121.Spectra.FreshRows
