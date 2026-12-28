import IU13BDerivedSeeds

namespace IU13B1.Derived
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
variable {M : ZFCModel.{0}} {X N j A B U a b d f g t R S Y H κ δ l z : M.obj}
set_option maxHeartbeats 2300000

open Emb
/-- Internal test on a relation of successive states. The witness
relation has a unique value at each internal natural number. -/
def Chain (M : ZFCModel.{0}) (X o R f : M.obj) :=
  ∃ b, M.mem b X ∧ ∀ i, M.mem i X → M.mem i o →
    ∃ Y, M.mem Y X ∧ ∃ y, M.mem y X ∧ ∃ h, M.mem h X ∧ ∃ z, M.mem z X ∧
      Link M X f i Y ∧ Link M X b i y ∧ M.mem y Y ∧
      (∀ v, M.mem v X → (M.mem v h ↔ M.mem v i ∨ v = i)) ∧
      Link M X b h z ∧ Link M X R y z ∧
      ∀ u, M.mem u X → Link M X b i u → u = y

theorem triple_link (M : ZFCModel.{0}) (F i y : Nat) (a : F < 10) (b : i < 10) (c : y < 10) :
    Adm M (fun X v => Link M X (v F) (v i) (v y)) := by
  have l := ((member M 13 11).iff ((equal M 13 i).or (equal M 13 i))).all 13
  have r := ((member M 13 12).iff ((equal M 13 i).or (equal M 13 y))).all 13
  have e := ((member M 13 10).iff ((equal M 13 11).or (equal M 13 12))).all 13
  have t := ((((member M 10 F).and (l.and (r.and e))).some 12).some 11).some 10
  apply t.congr
  intro X v
  simp only [Function.update_self, Function.update_of_ne (show F ≠ 10 by omega),
    Function.update_of_ne (show F ≠ 11 by omega), Function.update_of_ne (show F ≠ 12 by omega),
    Function.update_of_ne (show i ≠ 10 by omega), Function.update_of_ne (show i ≠ 11 by omega),
    Function.update_of_ne (show i ≠ 12 by omega), Function.update_of_ne (show i ≠ 13 by omega),
    Function.update_of_ne (show y ≠ 10 by omega), Function.update_of_ne (show y ≠ 11 by omega),
    Function.update_of_ne (show y ≠ 12 by omega), Function.update_of_ne (show y ≠ 13 by omega)]
  rfl

theorem chain_formula (M : ZFCModel.{0}) :
    Adm M (fun X v => Chain M X (v 0) (v 1) (v 2)) := by
  have r := ((member M 9 7).iff ((member M 9 4).or (equal M 9 4))).all 9
  have l := ((triple_link M 3 4 9 (by decide) (by decide) (by decide)).imp (equal M 9 6)).all 9
  have k := (triple_link M 1 6 8 (by decide) (by decide) (by decide)).and l
  have m := r.and ((triple_link M 3 7 8 (by decide) (by decide) (by decide)).and k)
  have s := (triple_link M 3 4 6 (by decide) (by decide) (by decide)).and ((member M 6 5).and m)
  have v := (triple_link M 2 4 5 (by decide) (by decide) (by decide)).and s
  exact (((member M 4 0).imp ((((v.some 8).some 7).some 6).some 5)).all 4).some 3

end IU13B1.Derived
