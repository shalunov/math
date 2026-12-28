import IU11121RowsPatternStep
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

def CanReadPatterns (d : MeasuredIteration V Z J) (book : ScaleBook d) (A h p F : V.obj) :=
  ∀ D, DenseBelow d.order p D → ∃ q L Y, Forcing.Refines d.order q p ∧
    (∀ i, V.mem i F → MadeMove d book h p q i) ∧ Patterns V A F D L Y ∧ PatternRead d book q L Y

theorem CanReadPatterns.empty (d : MeasuredIteration V Z J) (book : ScaleBook d)
    (A h : V.obj) (hp : d.order.valid p) : CanReadPatterns d book A h p V.empty := by
  intro D dense
  obtain ⟨q,mq,qp⟩ := dense.2 _ (Forcing.self hp)
  obtain ⟨R,r⟩ := V.relate (V.singleton V.empty) D (V.env q) (fun z => z 1 = z 2) (by sets16410)
  obtain ⟨Y,m,e⟩ := select r (fun _ _ => ⟨_,mq,rfl⟩)
  have one (x) := Forcing.singleton_iff V.laws V.empty x
  refine ⟨q,V.singleton V.empty,Y,qp,fun _ a => (V.laws.empty_spec _ a).elim,
    ⟨fin_single V V.empty,?_,m,?_⟩,?_⟩
  · intro f mf
    obtain rfl := (one _).mp mf
    exact ⟨fun _ h => (V.laws.empty_spec _ h).elim,fun _ h => (V.laws.empty_spec _ h).elim⟩
  · intro f g a b ne
    exact (ne (((one _).mp a).trans ((one _).mp b).symm)).elim
  intro t tq
  have mem := (one _).mpr rfl
  have eq : V.app Y V.empty = q := e _ mem
  exact ⟨t,V.empty,q,Forcing.self tq.1,mem,eq ▸ (m.2 _ mem).2,
    fun _ _ h => (V.laws.empty_spec _ h).elim,tq⟩

theorem CanReadPatterns.add_last [Countable V.obj] (old : CanReadPatterns D₀ book A h p F)
    (hp : D₀.order.valid p) (alph : StemAlphabet V A) (next : V.mem (V.succ i) J)
    (ready : ReadyIndex D₀ book h p i) (before : V.sub F i) :
    CanReadPatterns D₀ book A h p (V.adjoin F i) := by
  intro D dense
  obtain ⟨mi,x,y,j,m,edge,mj,dp,can⟩ := ready
  have off : ¬V.mem i F := by
    intro bad
    obtain ⟨a,ma,no⟩ := V.laws.foundation (V.singleton i)
      (nonempty_set ((Forcing.singleton_iff V.laws _ _).mpr rfl))
    obtain rfl := (Forcing.singleton_iff V.laws _ _).mp ma
    exact no _ (before _ bad) ma
  obtain ⟨u,pr⟩ := prefix_exists V p i
  let P := book.table.code i mi
  have cal := book.correct i mi x y m
  obtain ⟨q,T,X,qp,pq,move,tag,dx,all⟩ := label_renewal D₀ mi P alph cal hp dp pr dense mj (can _ pr)
  obtain ⟨r,L,Y,rp,prior,tab,rd⟩ := old _ dx
  obtain ⟨U,fam,sel⟩ := select_tables D₀ mi P tab (fun _ a => (dx.1 _ a).1) all
  obtain ⟨L₁,Y₁,new,joint⟩ := expanded_table tab fam off
  obtain ⟨v,pv⟩ := prefix_exists V r i
  have vu := (rp.2.2.2 i mi v u pv pr).1
  obtain ⟨t,tp,dt,pt,ev⟩ := lift_and_set hp mi pr vu (x:=V.app q i)
    (fun _ g a => (valid_prefix qp.1.1 mi pq).2 (qp.2.2.1 _ dp) _ g (g.weaker _ a _ vu))
    (fun l _ g a => (qp.2.2.2 i mi u u pq pr).2 l _ g (g.weaker _ a _ vu))
  obtain ⟨b,pb⟩ := prefix_exists V t (V.succ i)
  have alts := pattern_step D₀ book mi next cal (fun _ a => (dense.1 _ a).1) tag tp.1 dt
    pt pb ev before tab (rd.project tab rp.1 mi before pv) sel new joint
  obtain ⟨s,sp,ps,cover⟩ := pattern_tail D₀ book next tp pb new dense.1 alts
  have sv := common_prefix pb ps (show V.sub i (V.succ i) from
    fun _ a => (V.mem_succ _ _).mpr (.inl a)) pt
  refine ⟨s,L₁,Y₁,sp,?_,new,cover⟩
  intro k mk
  rcases (V.adjoin_iff _ _ _).mp mk with a|rfl
  · exact (prior k a).before rp.1 sp.1 pv sv mi (before k a)
  refine ⟨mi,x,y,j,m,edge,dp,sp.2.2.1 _ dp,?_⟩
  intro z pz G g zg
  obtain rfl := unique_prefix V.laws sv pz
  have ss : Supported V J s := sp.1.1.1
  have st' : Supported V J t := tp.1.1.1
  rw [ss.eval ((before_cut ps pb ((V.mem_succ _ _).mpr (.inr rfl)) _).mpr (st'.at dt)),ev G g zg]
  exact move G g (g.weaker _ zg _ vu)

end
end IU11121.Spectra.FreshRows
