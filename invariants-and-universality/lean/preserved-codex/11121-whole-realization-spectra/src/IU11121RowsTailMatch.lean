import IU11121RowsTailValidity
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

theorem tail_match [Countable V.obj] (d : MeasuredIteration V Z J) (mj : V.mem j J)
    (P : Presentation (d.stages j).forcing)
    (tail : BuiltTail d P.edges j f p B s)
    (mw : V.mem w B) (wp : Forcing.Refines d.order w p)
    (aw : V.atPair f a w) (pw : Forcing.Prefix V.toSets w j b)
    (ab : Forcing.Refines (d.stages j).forcing a b)
    (rs : Forcing.Refines d.order r s)
    (pr : Forcing.Prefix V.toSets r j l) (la : Forcing.Refines (d.stages j).forcing l a) :
    Forcing.Refines d.order r w := by
  have sr : Supported V J r := rs.1.1.1
  have sw : Supported V J w := wp.1.1.1
  obtain ⟨H,X,c,e,x,y,row⟩ := d.run.records _ mj
  have head := ((d.coherent mj row).2 _ _).mp (la.trans ab)
  refine refine_by_actions wp.1 sr ?_ (condition_bounds rs.1) ?_
  · intro k m
    by_cases h : V.mem k j
    · exact ((prefix_dom pr).mp (head.2.2.1 _ ((prefix_dom pw).mpr ⟨m,h⟩))).1
    exact rs.2.2.1 _ (tail.1 _ mw _ h m)
  intro k mk v t pv pt vt
  refine ⟨(valid_prefix rs.1.1 mk pv).2,?_⟩
  intro dk
  by_cases kj : V.mem k j
  · have sub := (ord_mem d.ord mj).1 _ kj
    have db := (prefix_dom pw).mpr ⟨dk,kj⟩
    have h := (head.2.2.2 k kj v t (same_prefix pr sub pv) (same_prefix pw sub pt)).2 db
    rw [sr.prefix_value pr (head.2.2.1 _ db),sw.prefix_value pw db] at h
    exact h
  have ds := tail.1 _ mw _ kj dk
  have step := (tail_spec d mk wp.2.1 (tail.2 _ kj ds)).2.2.2
    _ _ _ _ _ aw (sw.at dk) pt vt (same_prefix pv (sub_later d.ord mj mk kj) pr)
    ((P.edge _ _).mpr la)
  obtain ⟨z,pz⟩ := prefix_exists V s k
  intro G g vg
  exact (d.stages k).transitive _ g _ _ _
    ((rs.2.2.2 k mk v z pv pz).2 ds G g vg) (step G g vg)

end
end IU11121.Spectra.FreshRows
