import IU11121RowsCellAlphabet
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

def CellClock (V : ZFCModel.{0}) (A f : V.obj) :=
  CellAlphabet V A ∧ ∃ U, V.Product A V.omega U ∧ V.Map f U V.omega ∧ V.InjOn f U

theorem cell_clock (V : ZFCModel.{0}) : ∃ A f, CellClock V A f := by
  obtain ⟨A,ma⟩ := cell_alphabet V
  obtain ⟨U,⟨f,h,i⟩,pr⟩ := small_box ma.1 (V.refl_bound V.omega)
  exact ⟨A,f,ma,U,pr,h,i⟩

def QueryAt (V : ZFCModel.{0}) (f n x : V.obj) :=
  ∃ k t, t = V.ordered x k ∧ V.atPair f t n

theorem CellClock.same (clock : CellClock V A f) (a : QueryAt V f n x) (b : QueryAt V f n y) :
    x = y := by
  obtain ⟨_,_,_,m,h⟩ := clock
  obtain ⟨k,_,rfl,a⟩ := a
  obtain ⟨l,_,rfl,b⟩ := b
  exact (ordered_inj (M:=V) (h _ _ (pair_domain m a).1 (pair_domain m b).1
    ((map_at m a).trans (map_at m b).symm))).1

theorem CellClock.late (clock : CellClock V A f) (mx : V.mem x A) (b : Iℕ V) :
    ∃ a : Iℕ V, b < a ∧ QueryAt V f a.val x := by
  obtain ⟨_,U,pr,m,h⟩ := clock
  have inU (k) (mk : V.mem k V.omega) := (pr (V.ordered x k)).mpr ⟨x,k,mx,mk,rfl⟩
  by_contra none
  apply smaller V.omega_card (V.laws.infinity.1.2 _ b.num)
  obtain ⟨T,t⟩ := V.relate V.omega (V.succ b.val) (push f (V.env x))
    (fun z => ∃ p, p = V.ordered (z 3) (z 0) ∧ V.atPair (z 2) p (z 1))
    (by sets16410)
  obtain ⟨q,mq,e⟩ := select t (by
    intro k mk
    obtain ⟨ma,key⟩ := m.2 _ (inU k mk)
    let a : Iℕ V := ⟨_,ma⟩
    have le : a ≤ b := le_of_not_gt (fun lt => none ⟨a,lt,k,_,rfl,key⟩)
    refine ⟨a.val,?_,_,rfl,key⟩
    rw [← next_val]
    exact ProductSpace.N.lt.mp (lt_of_le_of_lt le (plus_incr b ProductSpace.N.one_pos)))
  refine ⟨q,mq,?_⟩
  intro i j mi mj eq
  obtain ⟨_,rfl,hi⟩ := e i mi
  obtain ⟨_,rfl,hj⟩ := e j mj
  exact (ordered_inj (M:=V) (h _ _ (inU _ mi) (inU _ mj)
    ((map_at m hi).trans (eq.trans (map_at m hj).symm)))).2

end
end IU11121.Spectra.FreshRows
