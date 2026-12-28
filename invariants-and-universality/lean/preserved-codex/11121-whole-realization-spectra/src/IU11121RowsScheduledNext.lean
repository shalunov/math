import IU11121RowsAdvanceClock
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

theorem dense_restriction (P : Presentation O)
    (dense : DenseBelow O r D) (pr : Forcing.Refines O p r) :
    ∃ E, V.sub E D ∧ DenseBelow O p E := by
  obtain ⟨E,h⟩ := V.cut D (push P.edges (V.env p))
    (fun z => V.atPair (z 1) (z 0) (z 2)) (by sets16410)
  refine ⟨E,fun _ m => ((h _).mp m).1,fun _ m => (P.edge _ _).mp ((h _).mp m).2,?_⟩
  intro q qp
  obtain ⟨w,mw,wq⟩ := dense.2 q (qp.trans pr)
  exact ⟨w,(h _).mpr ⟨mw,(P.edge _ _).mpr (wq.trans qp)⟩,wq⟩

theorem scheduled_next [Countable V.obj] (mn : V.mem n V.omega)
    (next : ∀ i, V.mem i J → V.mem (V.succ i) J)
    (sc : Schedule D₀ book r X (V.succ n) f)
    (ex : V.atPair X (V.succ n) D) (dense : DenseBelow D₀.order r D) :
    ∃ y, Scheduled D₀ book r X (V.succ n) f y := by
  obtain ⟨p,F,h,a,S,B,last⟩ := sc.entry ((V.mem_succ _ _).mpr (.inr rfl))
  obtain ⟨T,g,ts,mg,ft,queue,age,ready⟩ := scheduled_front mn sc last
  obtain ⟨E,se,de⟩ := dense_restriction D₀.presentation dense last.root
  obtain ⟨q,U,qp,act,su,fu,pred⟩ := simultaneous_decision D₀ book last.root.1 ft
    (fun i m => next _ (last.inside _ (ts _ m))) ready E de
  have sq : Supported V J q := qp.1.1.1
  obtain ⟨Y,b,listed⟩ := listed_support sq
  refine ⟨_,q,T,g,b,Y,U,D,rfl,ex,qp.trans last.root,
    fun i m => (listed.1 _).mpr (qp.2.2.1 _ ((last.listed.1 _).mp (ts _ m))),
    fun i m => sq.dom ((listed.1 _).mp m),listed,mg,ft,join_sub (V:=V) su se,fu,pred,
    queue,fun k => (V.succ_ne _ k).elim,?_⟩
  intro l p' F' h' a' S' B' m
  obtain ⟨_,mf⟩ := sc.1
  have ml := (pair_domain mf m).1
  rcases (V.mem_succ _ _).mp ml with lt|rfl
  · refine ⟨qp.trans (last.prior _ _ _ _ _ _ _ lt m).1,?_⟩
    intro eq
    have no := V.succ_inj mn (V.omega_ord.1 _ mn _ lt) eq
    exact (not_self V _ (no ▸ lt)).elim
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := sc.unique last.entry m
  exact ⟨qp,fun _ => ⟨age,act⟩⟩

theorem scheduled_zero (book : ScaleBook D₀)
    (hp : D₀.order.valid r) (mf : V.Map f V.empty Y)
    (ex : V.atPair X V.empty D) (dense : DenseBelow D₀.order r D) :
    ∃ y, Scheduled D₀ book r X V.empty f y := by
  obtain ⟨p,B,pr,_,sb,fb,pred⟩ := CanDecide.empty D₀ book V.empty hp D dense
  have sp : Supported V J p := pr.1.1.1
  obtain ⟨S,a,li⟩ := listed_support sp
  have nil : V.Map V.empty V.empty V.omega := ⟨fun _ m => (V.laws.empty_spec _ m).elim,
    fun _ m => (V.laws.empty_spec _ m).elim⟩
  exact ⟨_,p,V.empty,V.empty,a,S,B,D,rfl,ex,pr,fun _ m => (V.laws.empty_spec _ m).elim,
    fun _ m => sp.dom ((li.1 _).mp m),li,nil,finite_num V V.laws.infinity.1.1,sb,fb,pred,
    fun _ _ _ _ _ _ _ m => (V.laws.empty_spec _ (pair_domain mf m).1).elim,fun _ => rfl,
    fun _ _ _ _ _ _ _ m => (V.laws.empty_spec _ (pair_domain mf m).1).elim⟩

end
end IU11121.Spectra.FreshRows
