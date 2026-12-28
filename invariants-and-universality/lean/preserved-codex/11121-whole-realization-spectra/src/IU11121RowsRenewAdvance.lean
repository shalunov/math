import IU11121RowsCoverAdvance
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

def ProtectStep (d : MeasuredIteration V Z J) (i x y j p s : V.obj)
    (P : Presentation (d.stages i).forcing) (κ : Measured.Kind) :=
  ∀ u, Forcing.Prefix V.toSets s i u →
    CoordinateMove P κ u x y (d.stages i).carrier (V.app p i) (V.app s i) j

theorem renew_advance [Countable V.obj] (d : MeasuredIteration V Z J)
    (mi : V.mem i J) (next : V.mem (V.succ i) J)
    (P : Presentation (d.stages i).forcing)
    (cal : StageCalibration P κ (d.stages i).carrier (d.stages i).relation x y)
    (hp : d.order.valid p) (dp : Dom V.toSets p i) (pr : Forcing.Prefix V.toSets p i u)
    (dense : DenseBelow d.order p D) (mj : V.mem j V.omega)
    (can : CoordinateReady P κ u x y (d.stages i).carrier (V.app p i) j) :
    ∃ X, DenseBelow d.order p X ∧
      ∀ r F, Forcing.Refines d.order r p → V.sub F X → FiniteSet V F →
        PredenseBelow d.order r F →
        ∃ s B v, Forcing.Refines d.order s p ∧ Forcing.Prefix V.toSets r i v ∧
          Forcing.Prefix V.toSets s i v ∧ ProtectStep d i x y j p s P κ ∧
          V.sub B D ∧ FiniteSet V B ∧ PredenseBelow d.order s B := by
  obtain ⟨q,qp,pq,move,A,den,each⟩ := coordinate_renewal d mi P cal hp dp pr dense mj can
  obtain ⟨X,dx,hit⟩ := lift_dense_prefix d mi pr den
  refine ⟨X,dx,?_⟩
  intro r F rp sub fin pred
  obtain ⟨v,pv⟩ := prefix_exists V r i
  have vu := (rp.2.2.2 i mi v u pv pr).1
  obtain ⟨t,tp,dt,pt,ev⟩ := lift_and_set hp mi pr vu (x:=V.app q i)
    (fun _ g m => (valid_prefix qp.1.1 mi pq).2 (qp.2.2.1 _ dp) _ g (g.weaker _ m _ vu))
    (fun h _ g m => (qp.2.2.2 i mi u u pq pr).2 h _ g (g.weaker _ m _ vu))
  have vD (w) (m : V.mem w D) := (dense.1 _ m).1
  obtain ⟨B,U,sb,fb,col,rd⟩ := collect_read d mi P vD
    (fun w m => (dx.1 w (sub _ m)).1) fin (κ:=κ) (x:=x) (y:=y) (q:=V.app q i) (by
      intro w mw
      obtain ⟨a,pa,ma⟩ := hit _ (sub _ mw)
      exact ⟨a,pa,each a ma⟩)
  obtain ⟨b,pb⟩ := prefix_exists V t (V.succ i)
  have alts := advance_prefix d mi next P cal (fun _ m => vD _ (sb _ m)) col tp.1 dt pt pb ev
    (prefix_predense d mi pv rp.1 pred) rd
  have sm := ZFCModel.trans (small_of_equinum (size_spec fb).2)
    (sub_bound (V.omega_ord.1 _ (size_spec fb).1))
  obtain ⟨s,sp,ps,cover⟩ := tail_amalgamation d next tp pb sm
    (fun _ m => dense.1 _ (sb _ m)) alts
  have sv := common_prefix pb ps (show V.sub i (V.succ i) from
    fun _ m => (V.mem_succ _ _).mpr (.inl m)) pt
  refine ⟨s,B,v,sp,pv,sv,?_,sb,fb,cover⟩
  intro z pz G g zg
  obtain rfl := unique_prefix V.laws sv pz
  have ss : Supported V J s := sp.1.1.1
  have st' : Supported V J t := tp.1.1.1
  rw [ss.eval ((before_cut ps pb ((V.mem_succ _ _).mpr (.inr rfl)) _).mpr (st'.at dt)),ev G g zg]
  exact move G g (g.weaker _ zg _ vu)

end
end IU11121.Spectra.FreshRows
