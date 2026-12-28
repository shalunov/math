import IU11121RowsTraceEvent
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

variable {b' c' g' μ' Y' : W.obj}

def BaseChange.integer (bc : BaseChange V W ι) (a : Iℕ V) : Iℕ W :=
  ⟨ι a.val,(bc.nat _).mpr a.2⟩

theorem BaseChange.int_pos (bc : BaseChange V W ι) (pa : 0 < α) : 0 < bc.integer α := by
  apply ProductSpace.N.lt.mpr
  change W.mem W.empty (ι α.val)
  rw [← bc.empty,bc.mem]
  exact ProductSpace.N.lt.mp pa

theorem BinaryTrace.lower (tr : BinaryTrace V S T) (P : Data V V.omega Y b c g μ)
    (ms : V.mem S b) (bc : BaseChange V W ι) (Q : Data W W.omega Y' b' c' g' μ')
    {j D : W.obj} (mj : W.mem j W.omega) (ev : TraceEvent W Y' (ι T) j D)
    (l : V.mem (frac α β) (V.app μ S)) (pa : 0 < α) (pb : 0 < β) :
    W.mem (frac (bc.integer α) (bc.integer β)) (W.app μ' D) := by
  obtain ⟨i,mi,rfl⟩ := bc.naturals mj
  obtain ⟨A,ta⟩ := tabulate V i S
  obtain ⟨F,sp⟩ := V.map_space i V.two
  have lo := binary_trace_mass P ms mi ta sp l pb
  have tw := tr.transport P.alg.1 (P.sub ms) mi ta bc Q.alg.1 ev
  have fw : Space W (ι i) (ι F) := by
    unfold Space
    rw [← bc.two]
    exact bc.space mi sp
  have fi : FiniteSubset W.toSets (ι i) W.omega :=
    ⟨W.omega_ord.1 _ mj,finite_num W mj⟩
  have md := (Q.led.1 _).mpr ⟨ev.local.1,_,fi,ev.local.2⟩
  have val := value Q.alg.1 Q.led ev.local.1 fi ev.local.2 tw fw
  rw [← Q.same md] at val
  apply (val _).mpr
  refine ⟨positive (bc.int_pos pa) (bc.int_pos pb),
    (frac_lt (bc.int_pos pb) (space_pos fi.2 fw)).mpr ?_⟩
  have e := bc.multiply (n:=bc.integer α) (α:=α) (β:=number V F) rfl
    (bc.number (finite_space (finite_num V mi) sp))
  have d := bc.multiply (m:=bc.integer β) (α:=number V A) (β:=β)
    (bc.number (table_small (finite_num V mi) ta)) rfl
  rw [ProductSpace.N.lt,e,d,bc.mem]
  exact ProductSpace.N.lt.mp lo

theorem BinaryTrace.positive (tr : BinaryTrace V S T) (P : Data V V.omega Y b c g μ)
    (pos : IU11121.Positive V.toSets b μ S) (bc : BaseChange V W ι)
    (std : StandardApp W) (Q : Data W W.omega Y' b' c' g' μ') :
    ∃ A, IU11121.Positive W.toSets b' μ' A ∧ ∀ w, W.mem w A → FrequentTrace W (ι T) w := by
  obtain ⟨m,hm,big⟩ := mass_grid P pos 0
  have l := (below_grid (P.cut pos.1) hm).resolve_left big.ne'
  obtain ⟨D,wt⟩ := low_set (bc.integer (cost V μ S m)) (bc.integer m)
  obtain ⟨f,mf,e⟩ := event_sequence Q (ι T)
  obtain ⟨A,ma,lo,h⟩ := limsup_lower std Q mf (weight_cut (bc.int_pos hm) wt) (by
    intro i mi
    have hit := tr.lower P pos.1 bc Q mi (e _ mi) l big hm
    refine ⟨i,mi,fun _ t => t,?_⟩
    intro q mq
    obtain ⟨pq,u⟩ := (wt _).mp mq
    exact (Q.cut (mf.2 i mi).1).2.2 _ _ pq hit u)
  refine ⟨A,⟨ma,fun eq => weight_pos (bc.int_pos big) (bc.int_pos hm) wt
    (empty_bound (by rwa [eq] at lo))⟩,?_⟩
  intro w mw i mi
  obtain ⟨j,mj,ij,k⟩ := ((h w).mp mw).2 i mi
  obtain ⟨_,v,mv,vm,vw⟩ := (e _ mj w).mp k
  exact ⟨j,v,mj,ij,mv,vm,vw⟩

end
end IU11121.Spectra.FreshRows
