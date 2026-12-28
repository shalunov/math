import IU11121RowsStageSplice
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
variable {O : Forcing.Order V.toSets} {P : Presentation O} {G₀ : Set V.obj}

variable {κ : Measured.Kind} {φ : Formula}
open IU11121.InternalTree
variable {c₀ e₀ a₀ b₀ c₁ e₁ a₁ b₁ h₀ h₁ B₀ B₁ : V.obj}
variable {ψ : Formula}

variable {st : V.obj → Forcing.Stage V.toSets}
variable {D₀ : MeasuredIteration V Z J}

theorem bounds_to_end (d : MeasuredIteration V Z J) (mi : V.mem i J)
    (row : V.atPair d.history i (stageRecord V H B c e a b)) : V.sub B d.names := by
  obtain ⟨f,pr⟩ := prefix_exists V d.history i
  exact room_grows (d.run.read mi pr row).1 d.room (record_support d.room.1 d.room.2.1 row).1

theorem bounds_increase (d : MeasuredIteration V Z J) (mi : V.mem i J) (mj : V.mem j J)
    (ij : V.mem i j) (row : V.atPair d.history i (stageRecord V H B c e a b))
    (row' : V.atPair d.history j (stageRecord V h₁ B₁ c₁ e₁ a₁ b₁)) :
    V.sub B B₁ := by
  obtain ⟨f,pr⟩ := prefix_exists V d.history i
  obtain ⟨g,ps⟩ := prefix_exists V d.history j
  have room := (d.run.read mj ps row').1
  have ri := (prefix_at ps).mpr ⟨row,ij⟩
  exact room_grows (d.run.read mi pr row).1 room (record_support room.1 room.2.1 ri).1

theorem splice_bounds [Countable V.obj] (mi : V.mem i J) (hp : D₀.order.valid p)
    (hr : (D₀.stages i).forcing.valid r) (pr : Forcing.Prefix V.toSets s i r)
    (tail : ∀ j, ¬V.mem j i → ∀ x, V.atPair s j x ↔ V.atPair p j x) : NameBounds D₀ s := by
  obtain ⟨H,B,c,e,a,b,row⟩ := D₀.run.records i mi
  have val := ((D₀.coherent mi row).1 _).mp hr
  constructor
  · intro j x m
    by_cases ji : V.mem j i
    · exact bounds_to_end D₀ mi row _ (val.2 j x ((prefix_at pr).mpr ⟨m,ji⟩))
    exact hp.2 _ _ ((tail _ ji _).mp m)
  intro j mj h₁ B₁ c₁ e₁ a₁ b₁ row' k x kj m
  by_cases ki : V.mem k i
  · have inR := (prefix_at pr).mpr ⟨m,ki⟩
    rcases D₀.ord.2.2 i j mi mj with eq|ij|ji
    · subst j
      exact (((D₀.coherent mi row').1 _).mp hr).2 k x inR
    · exact bounds_increase D₀ mi mj ij row row' _ (val.2 k x inR)
    obtain ⟨q,pq⟩ := prefix_exists V r j
    have good := (valid_prefix val.1 ji pq).1
    exact (((D₀.coherent mj row').1 _).mp good).2 k x ((prefix_at pq).mpr ⟨inR,kj⟩)
  exact (condition_bounds hp).2 _ mj _ _ _ _ _ _ row' _ _ kj ((tail k ki x).mp m)

theorem lift_initial [Countable V.obj] (mi : V.mem i J) (hp : D₀.order.valid p)
    (pq : Forcing.Prefix V.toSets p i q) (le : Forcing.Refines (D₀.stages i).forcing r q) :
    ∃ s, Forcing.Refines D₀.order s p ∧ Forcing.Prefix V.toSets s i r := by
  obtain ⟨H,B,c,e,a,b,row⟩ := D₀.run.records i mi
  obtain ⟨vr,vq,ext⟩ := ((D₀.coherent mi row).2 _ _).mp le
  have sr : Supported V i r := vr.1.1
  have sp : Supported V J p := hp.1.1
  obtain ⟨s,ss,pr,tail,dom⟩ := stage_splice sp sr (D₀.ord.1 _ mi)
    (fun j m d => ext.1 _ ((prefix_dom pq).mpr ⟨d,m⟩))
  refine ⟨s,refine_by_actions hp ss dom (splice_bounds mi hp le.1 pr tail) ?_,pr⟩
  intro j mj u v pu pv ref
  by_cases ji : V.mem j i
  · have sub := (ord_mem D₀.ord mi).1 _ ji
    have ru := same_prefix pr sub pu
    have qv := same_prefix pq sub pv
    constructor
    · intro h
      have rd := (prefix_dom pr).mpr ⟨h,ji⟩
      rw [← ss.prefix_value pr rd]
      exact (valid_prefix vr.1 ji ru).2 rd
    intro h
    have qd := (prefix_dom pq).mpr ⟨h,ji⟩
    rw [← ss.prefix_value pr (ext.1 _ qd),← sp.prefix_value pq qd]
    exact (ext.2 j ji u v ru qv).2 qd
  exact same_action hp.1 ss mj pv ref (tail _ ji)

end
end IU11121.Spectra.FreshRows
