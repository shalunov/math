import IU11121RowsFiniteCollection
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

theorem lift_dense_prefix [Countable V.obj] (d : MeasuredIteration V Z J)
    (mi : V.mem i J) (pr : Forcing.Prefix V.toSets p i u)
    (dense : DenseBelow (d.stages i).forcing u A) :
    ∃ X, DenseBelow d.order p X ∧ ∀ w, V.mem w X →
      ∃ v, Forcing.Prefix V.toSets w i v ∧ V.mem v A := by
  obtain ⟨X,rx⟩ := V.cut d.presentation.carrier
    (push d.presentation.edges (push p (push i (V.env A))))
    (fun z => V.atPair (z 1) (z 0) (z 2) ∧ ∃ v, Forcing.Prefix V.toSets (z 0) (z 3) v ∧
      V.mem v (z 4)) (by unfold Forcing.Prefix; sets16410)
  refine ⟨X,⟨fun _ m => (d.presentation.edge _ _).mp ((rx _).mp m).2.1,?_⟩,
    fun _ m => ((rx _).mp m).2.2⟩
  intro q qp
  obtain ⟨v,pv⟩ := prefix_exists V q i
  obtain ⟨t,mt,tv⟩ := dense.2 v (qp.2.2.2 i mi v u pv pr).1
  obtain ⟨w,wq,pt⟩ := lift_initial mi qp.1 pv tv
  exact ⟨w,(rx _).mpr ⟨(d.presentation.valid _).mpr wq.1,
    (d.presentation.edge _ _).mpr (wq.trans qp),t,pt,mt⟩,wq⟩

theorem collect_read [Countable V.obj] (d : MeasuredIteration V Z J)
    (mi : V.mem i J) (P : Presentation (d.stages i).forcing)
    (valid : ∀ w, V.mem w D → d.order.valid w)
    (valF : ∀ w, V.mem w F → d.order.valid w) (fin : FiniteSet V F)
    (each : ∀ w, V.mem w F → ∃ v, Forcing.Prefix V.toSets w i v ∧
      ∃ B U, V.sub B D ∧ FiniteSet V B ∧ ProjectedColumn V B i U ∧ LocalRead P κ v x y q U) :
    ∃ B U, V.sub B D ∧ FiniteSet V B ∧ ProjectedColumn V B i U ∧
      ∀ w, V.mem w F → ∀ v, Forcing.Prefix V.toSets w i v → LocalRead P κ v x y q U := by
  obtain ⟨φ,code⟩ := UniversalCode.readsC κ 0 1 2 3
  obtain ⟨R,rr⟩ := V.relate F (V.power D)
    (push i (push P.edges (push x (push y (V.env q)))))
    (fun z => ∃ v T, Forcing.Prefix V.toSets (z 0) (z 2) v ∧
      ProjectedColumn V (z 1) (z 2) T ∧ ReadCode V φ (z 3) v (z 4) (z 5) (z 6) T) (by
        unfold ProjectedColumn
        repeat' first | apply prefixD | apply readCodeD | apply ZFCModel.D.atPair |
          apply ZFCModel.D.every | apply ZFCModel.D.iff | apply ZFCModel.D.some |
          apply ZFCModel.D.both | apply ZFCModel.D.atom)
  obtain ⟨B,sb,fb,all⟩ := collect_finite (R:=R) (D:=D) fin (by
    intro w mw
    obtain ⟨v,pv,b,T,h,sm,col,rd⟩ := each _ mw
    have ok := (valid_prefix (valF _ mw).1 mi pv).1
    exact ⟨b,h,sm,(rr.2 _ _ mw ((V.laws.power_spec _ _).mpr h)).mpr
      ⟨v,T,pv,col,(read_code_iff P (κ:=κ) code ok).mpr rd⟩⟩)
  obtain ⟨U,hu⟩ := projected_column d mi P (fun _ m => valid _ (sb _ m))
  refine ⟨B,U,sb,fb,hu,?_⟩
  intro w mw v pv G g vg
  obtain ⟨b,h,m⟩ := all _ mw
  obtain ⟨t,T,pt,col,rd⟩ := (rr.2 _ _ mw
    ((V.laws.power_spec _ _).mpr (join_sub (V:=V) h sb))).mp m
  obtain rfl := unique_prefix V.laws pv pt
  have ok := (valid_prefix (valF _ mw).1 mi pv).1
  exact ((read_code_iff P (κ:=κ) code ok).mp rd G g vg).increase
    (ProjectedColumn.mono col hu g h)

end
end IU11121.Spectra.FreshRows
