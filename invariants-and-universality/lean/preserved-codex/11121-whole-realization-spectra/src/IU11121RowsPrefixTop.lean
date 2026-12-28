import IU11121RowsNameSupply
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

theorem empty_prefix (V : ZFCModel.{0}) (i : V.obj) :
    Forcing.Prefix V.toSets V.empty i V.empty :=
  fun t => ⟨fun m => (V.laws.empty_spec t m).elim,And.left⟩

theorem MeasuredIteration.top [Countable V.obj] (d : MeasuredIteration V Z J)
    (mi : V.mem i J) (hp : (d.stages i).forcing.valid p) :
    Forcing.Refines (d.stages i).forcing p V.empty := by
  obtain ⟨H,B,c,e,a,b,row⟩ := d.run.records i mi
  obtain ⟨val,_⟩ := ((d.coherent mi row).1 _).mp hp
  obtain ⟨X,hX⟩ := bad_prefix_set d p V.empty
  have ok (j) (mj : V.mem j i) : PrefixStep V d.stages j p V.empty := by
    by_contra no
    obtain ⟨Y,hY⟩ := V.cut i (V.env X) (fun z => V.mem (z 0) (z 1)) (by sets16410)
    obtain ⟨k,mk,min⟩ := V.laws.foundation Y (nonempty_set ((hY _).mpr
      ⟨mj,(hX _).mpr ⟨d.ord.1 _ mi _ mj,no⟩⟩))
    obtain ⟨ki,bad⟩ := (hY _).mp mk
    obtain ⟨mem,fail⟩ := (hX _).mp bad
    obtain ⟨h,t,x,y,u,v,rec'⟩ := d.run.records k mem
    apply fail
    intro r q pr pq
    obtain rfl := unique_prefix V.laws (empty_prefix V k) pq
    refine ((d.coherent mem rec').2 _ _).mpr
      ⟨((d.coherent mem rec').1 _).mp (valid_prefix val ki pr).1,
        ((d.coherent mem rec').1 _).mp (d.starts _ mem),
        fun _ m => (V.laws.empty_spec _ m.choose_spec).elim,?_⟩
    intro l lk a b pa pb
    have li := (ord_mem d.ord mi).1 _ ki _ lk
    have prev : PrefixStep V d.stages l p V.empty := Classical.byContradiction fun h =>
      min _ lk ((hY _).mpr ⟨li,(hX _).mpr ⟨d.ord.1 _ mem _ lk,h⟩⟩)
    exact ⟨prev _ _ (prefix_cut pr pa ((ord_mem d.ord mem).1 _ lk)) pb,
      fun m => (V.laws.empty_spec _ m.choose_spec).elim⟩
  exact ((d.coherent mi row).2 _ _).mpr ⟨((d.coherent mi row).1 _).mp hp,
    ((d.coherent mi row).1 _).mp (d.starts _ mi),
    fun _ m => (V.laws.empty_spec _ m.choose_spec).elim,
    fun _ mj _ _ pu pv => ⟨ok _ mj _ _ pu pv,fun m => (V.laws.empty_spec _ m.choose_spec).elim⟩⟩

theorem MeasuredIteration.generic_top [Countable V.obj] (d : MeasuredIteration V Z J)
    (mi : V.mem i J) (g : Generic (d.stages i).forcing G₀) : V.empty ∈ G₀ := by
  obtain ⟨p,hp⟩ := g.nonempty
  exact g.weaker _ hp _ (d.top mi (g.valid _ hp))

end
end IU11121.Spectra.FreshRows
