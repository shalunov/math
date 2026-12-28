import IU11121RowsStreamClosed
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

def BinaryTrace (V : ZFCModel.{0}) (S T : V.obj) :=
  ∀ v, V.mem v T ↔ (∃ i, V.mem i V.omega ∧ V.Map v i V.two) ∧
    ∃ w, V.mem w S ∧ V.sub v w

theorem binary_trace (V : ZFCModel.{0}) (S : V.obj) : ∃ T, BinaryTrace V S T := by
  obtain ⟨Y,pr⟩ := V.cartesian V.omega V.two
  obtain ⟨T,h⟩ := V.cut (V.power Y) (push V.omega (push V.two (V.env S)))
    (fun s => (∃ i, V.mem i (s 1) ∧ V.Map (s 0) i (s 2)) ∧
      ∃ w, V.mem w (s 3) ∧ V.sub (s 0) w) (by sets16410)
  refine ⟨T,fun v => (h v).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨⟨i,mi,mv⟩,_⟩
  apply (V.laws.power_spec _ _).mpr
  intro x mx
  obtain ⟨n,mn,rfl⟩ := mv.1 _ mx
  exact (pr _).mpr ⟨n,_,V.omega_ord.1 _ mi _ mn,(mv.2 n mn).1,rfl⟩

def FrequentTrace (V : ZFCModel.{0}) (T w : V.obj) :=
  ∀ i, V.mem i V.omega → ∃ j v, V.mem j V.omega ∧ V.sub i j ∧
    V.mem v T ∧ V.Map v j V.two ∧ V.sub v w

theorem BinaryTrace.returns (tr : BinaryTrace V S T) (P : Data V V.omega Y b c g μ)
    (closed : ProductClosed V Y c S) (mw : V.mem w Y) (br : FrequentTrace V T w) :
    V.mem w S := by
  obtain ⟨O,⟨F,mf,_,un⟩,df⟩ := closed
  apply (df _).mpr
  refine ⟨mw,?_⟩
  intro h
  obtain ⟨n,mn,m⟩ := (un _).mp h
  obtain ⟨_,u,fin,ctl⟩ := (P.led.1 _).mp (mf.2 _ mn).1
  obtain ⟨i,mi,ui⟩ := finite_bound fin
  obtain ⟨j,v,mj,ij,mv,vm,sub⟩ := br i mi
  obtain ⟨_,x,mx,vx⟩ := (tr _).mp mv
  obtain ⟨xy,no⟩ := (df _).mp mx
  apply no
  apply (un _).mpr
  refine ⟨n,mn,(ctl w x mw xy ?_).mp m⟩
  intro k y mk
  have k' := ij _ (ui _ mk)
  have wk := sub _ (vm.2 _ k').2
  have xk := vx _ (vm.2 _ k').2
  constructor
  · intro e
    rwa [← map_at ((P.alg.1 _).mp mw) e,map_at ((P.alg.1 _).mp mw) wk]
  intro e
  rwa [← map_at ((P.alg.1 _).mp xy) e,map_at ((P.alg.1 _).mp xy) xk]

theorem binary_trace_mass (P : Data V V.omega Y b c g μ)
    (ms : V.mem S b) (mi : V.mem i V.omega)
    (ta : Table V i S A) (sp : Space V i F)
    (l : V.mem (frac α β) (V.app μ S)) (pb : 0 < β) :
    α * number V F < number V A * β := by
  obtain ⟨U,uy,su,ctl,t⟩ := table_hull P.alg.1 (P.sub ms) (V.omega_ord.1 _ mi) ta
  have fi : FiniteSubset V.toSets i V.omega := ⟨V.omega_ord.1 _ mi,finite_num V mi⟩
  have md := (P.led.1 _).mpr ⟨uy,i,fi,ctl⟩
  have val := value P.alg.1 P.led uy fi ctl t sp
  rw [← P.same md] at val
  exact (frac_lt pb (space_pos fi.2 sp)).mp
    ((val _).mp (P.mono ms (P.field md) su _ l)).2

end
end IU11121.Spectra.FreshRows
