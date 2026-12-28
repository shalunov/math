import IU11121RowsWeave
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


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

def RankedRelation (V : ZFCModel.{0}) (X p q C A D : V.obj) :=
  ∀ w, V.mem w D ↔ V.mem w X ∧
    V.atPair A (V.app C (V.app p w)) (V.app C (V.app q w))

theorem ranked_relation (std : StandardApp V) (X p q C A : V.obj) :
    ∃ D, RankedRelation V X p q C A D := by
  obtain ⟨D,rd⟩ := V.cut X (push p (push q (push C (V.env A))))
    (fun z => V.atPair (z 4) (V.app (z 3) (V.app (z 1) (z 0)))
      (V.app (z 3) (V.app (z 2) (z 0)))) (by solveTree11121 std)
  exact ⟨D,rd⟩

theorem clipped_trace (std : StandardApp V)
    (law : Data V V.omega Y b c g μ) (rank : Ranks V Y b μ l)
    (unit : OpenUnit V (V.app μ Y) i) (dist : Distribution V Y b μ l i B ν)
    (mp : V.Map p X Y) (reader : Meas V.toSets i B Y b f)
    (back : ∀ w, Recurrent V w → V.app f (V.app l w) = w)
    (clip : Meas V.toSets Y b i B C)
    (ec : ∀ y, V.mem y Y → V.mem (V.app l y) i → V.app C y = V.app l y)
    (rr : RankedRelation V X p q C A D)
    (tr : NullTraces V i B ν i B A) : AxisNull V Y b μ p q D := by
  intro t mt
  obtain ⟨u,mu,eu⟩ := measurable_follow reader mt
  obtain ⟨v,mv,ev⟩ := measurable_follow mu clip
  obtain ⟨N₀,mn,z,avoid⟩ := tr _ mv
  obtain ⟨E,me,pre,eq⟩ := dist.2 _ mn
  obtain ⟨R,mr,zr,rk⟩ := ranks_ae std law rank unit
  obtain ⟨S,_,un⟩ := event_cup law.alg me mr
  obtain ⟨ms,zs⟩ := IU11121.Spectra.null_cup law.probability me mr (eq.symm.trans z) zr un
  refine ⟨S,ms,zs,?_⟩
  intro w mw hit
  obtain ⟨mx,inA⟩ := (rr _).mp mw
  have y := (mp.2 _ mx).1
  rw [un]
  by_cases bad : V.mem (V.app p w) R
  · exact .inr bad
  obtain ⟨ry,iy⟩ := rk _ y bad
  refine .inl ((pre _).mpr ⟨y,Classical.byContradiction fun h => avoid _ iy h ?_⟩)
  rw [ev _ iy,eu _ iy,back _ ry,← hit]
  rwa [ec _ y iy] at inA

theorem both_recurring (std : StandardApp V)
    (law : Data V K X b c g μ) (streams : Data V V.omega Y d e t ν)
    (left : Axis V K X Y V.empty p) (right : Axis V K X Y V.one q) :
    AE V.toSets X b μ (fun w => Recurrent V (V.app p w) ∧ Recurrent V (V.app q w)) := by
  obtain ⟨_,a,_⟩ := left
  obtain ⟨_,b₀,_⟩ := right
  obtain ⟨E,me,ze,recw⟩ := recurrent_ae std streams
  obtain ⟨S,ms,ps,es,_⟩ := a.law_readout law streams me
  obtain ⟨T,mt,pt,et,_⟩ := b₀.law_readout law streams me
  obtain ⟨U,_,un⟩ := event_cup law.alg ms mt
  obtain ⟨mu,zu⟩ := IU11121.Spectra.null_cup law.probability ms mt (es.trans ze) (et.trans ze) un
  refine ⟨U,mu,zu,?_⟩
  intro w mw no
  exact ⟨recw _ (a.mp.2 _ mw).1 (fun h => no ((un _).mpr (.inl ((ps _).mpr ⟨mw,h⟩)))),
    recw _ (b₀.mp.2 _ mw).1 (fun h => no ((un _).mpr (.inr ((pt _).mpr ⟨mw,h⟩))))⟩

end
end IU11121.Spectra.FreshRows
