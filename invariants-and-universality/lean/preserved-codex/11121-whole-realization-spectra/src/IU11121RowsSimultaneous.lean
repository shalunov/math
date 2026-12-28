import IU11121RowsMultipleTest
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

theorem CanDecide.empty (d : MeasuredIteration V Z J) (book : ScaleBook d)
    (h : V.obj) (hp : d.order.valid p) : CanDecide d book h p V.empty := by
  intro D dense
  obtain ⟨w,mw,wp⟩ := dense.2 _ (Forcing.self hp)
  refine ⟨w,V.singleton w,wp,fun i m => (V.laws.empty_spec i m).elim,
    fun _ m => ((Forcing.singleton_iff V.laws _ _).mp m).symm ▸ mw,fin_single V w,?_⟩
  intro s sw
  exact ⟨w,s,(Forcing.singleton_iff V.laws _ _).mpr rfl,Forcing.self sw.1,sw⟩

theorem CanDecide.add_last [Countable V.obj] (old : CanDecide D₀ book h p F)
    (hp : D₀.order.valid p) (next : V.mem (V.succ i) J)
    (ready : ReadyIndex D₀ book h p i) (before : V.sub F i) :
    CanDecide D₀ book h p (V.adjoin F i) := by
  intro D dense
  obtain ⟨mi,x,y,j,m,edge,mj,dp,can⟩ := ready
  obtain ⟨u,pr⟩ := prefix_exists V p i
  obtain ⟨X,dx,renew⟩ := renew_advance D₀ mi next (book.table.code _ mi)
    (book.correct i mi x y m) hp dp pr dense mj (can u pr)
  obtain ⟨r,F',rp,prior,sf,fin,pred⟩ := old X dx
  obtain ⟨s,B,v,sp,rv,sv,mv,sb,fb,cover⟩ := renew r F' rp sf fin pred
  refine ⟨s,B,sp,?_,sb,fb,cover⟩
  intro k mk
  rcases (V.adjoin_iff _ _ _).mp mk with h|rfl
  · exact (prior k h).before rp.1 sp.1 rv sv mi (before k h)
  exact ⟨mi,x,y,j,m,edge,dp,sp.2.2.1 _ dp,mv⟩

theorem simultaneous_decision [Countable V.obj] (d : MeasuredIteration V Z J)
    (book : ScaleBook d) (hp : d.order.valid p)
    (fin : FiniteSet V F) (next : ∀ i, V.mem i F → V.mem (V.succ i) J)
    (ready : ∀ i, V.mem i F → ReadyIndex d book h p i) :
    CanDecide d book h p F := by
  have sub : V.sub F J := fun i m => (ready _ m).choose
  obtain ⟨X,rx⟩ := decision_set d book h p sub
  apply ((rx F).mp (last_induction d.ord sub fin ?_ ?_)).2
  · exact (rx _).mpr ⟨fun _ m => (V.laws.empty_spec _ m).elim,CanDecide.empty d book h hp⟩
  intro i t mi st ti mt
  apply (rx _).mpr
  exact ⟨fun _ m => ((V.adjoin_iff _ _ _).mp m).elim (st _) (fun e => e.symm ▸ mi),
    ((rx _).mp mt).2.add_last hp (next i mi) (ready i mi) ti⟩

end
end IU11121.Spectra.FreshRows
