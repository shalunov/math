import FilterRead1636
import OrdinaryGround1634
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}

open IU16410 (CountableModel)

/-- Includes the actual order, named generic, and the literal images of both
the ladder family and the third successor at the countable chain condition ending. -/
def Ending (V : ZFCModel.{0}) (T D : V.obj) :=
  ∃ s : Glass.System V, ∃ G, ∃ g : Generic s.order G,
    let o := Glass.System.blank V
    World s.code g o ∧ Preserves s.code g o ∧ ∃ z,
      let E := model s.code g o z
      CountableModel E ∧ ScaleAt E (inc g o T) ∧ Adec E ∧ Displays E ∧
        Guesses E (inc g o D) ∧ ClubGuess E (inc g o D)

theorem ending (b : Base V T) (w : Guesses V D) : Ending V T D := by
  obtain ⟨s⟩ := Glass.setup b
  obtain ⟨G,⟨g⟩,h⟩ := generic b.1 s.high
  have z := Glass.System.axioms g h
  exact ⟨s,G,g,world _ _ h,ccc_preserves _ _ h s.chain,z,
    countable b.1 _ _ _ z,end_quotient b w g h⟩

variable {v : Scale V} {Δ : Orders v}

def Preparation (a : Δ.Choices) (S : V.obj) :=
  let M := stage a
  let T := inc a.minimal.right (base V) v.c
  let D := inc a.minimal.right (base V) S
  World Δ.ground_codes.locks a.minimal.right (base V) ∧
  CountableModel M ∧ Prepared M T ∧ Guesses M D ∧ ClubGuess M D ∧
  ∃ b : Canvas.System M, b.T = T ∧ ∃ G, ∃ g : Generic b.full G,
    let o := Canvas.System.blank M
    let c := b.coded M.omegaTwo
    World c g o ∧ Preserves c g o ∧ ∃ z,
      let E := model c g o z
      Base E (inc g o b.T) ∧ Guesses E (inc g o D) ∧ ClubGuess E (inc g o D) ∧
        Ending E (inc g o b.T) (inc g o D)

theorem preparation (n : CountableModel V) (a : Δ.Choices) (sz : V.AtMost S V.omegaTwo)
    (u : ∀ l, V.mem l S ↔ Ladder V l) : Preparation a S := by
  obtain ⟨m,y,b,t,G,g,w,p,z,j⟩ := common n a
  have k := locked_guess a sz u
  have r := chain_guess _ g w.through z b.chain k
  exact ⟨world _ _ ((a.minimal.factor _ _).mp a.top₀).2,m,y,k,k.clubs,b,t,G,g,w,p,z,j,r,r.clubs,
    ending j r⟩

def NamedStages :=
  ∃ M : ZFCModel.{0}, CountableModel M ∧ M.GCH ∧
    ∃ v : Scale M, ∃ d : Orders v, ∃ a : d.Choices, ∃ S, M.AtMost S M.omegaTwo ∧
      (∀ l, M.mem l S ↔ Ladder M l) ∧ Preparation a S

theorem named_stages (h : Syntax.Con Syntax.ordinary) : NamedStages := by
  obtain ⟨M,n,j⟩ := Syntax.ordinary_gch h
  obtain ⟨v⟩ := levels M j
  obtain ⟨X,x⟩ := M.cartesian v.c M.omega
  obtain ⟨Y,y⟩ := M.cartesian M.omegaTwo M.omega
  let d : Orders v := ⟨X,Y,x,y⟩
  obtain ⟨a⟩ := d.filters n
  obtain ⟨S,sz,u⟩ := ground_ladders v
  exact ⟨M,n,j,v,d,a,S,sz,u,preparation n a sz u⟩

theorem NamedStages.quotient (w : NamedStages) :
    ∃ M : ZFCModel.{0}, CountableModel M ∧ ∃ T D, ScaleAt M T ∧ Adec M ∧ Displays M ∧
      Guesses M D ∧ ClubGuess M D := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,s,_,g,_,_,z,n,t⟩ := w
  exact ⟨model s.code g _ z,n,_,_,t⟩

end IU1636.Relative
