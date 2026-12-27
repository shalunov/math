import IU13BEmbComplete
import IU13BWExtract

/-! Transfer the existential child test, with the three arguments
packed into one pair of pairs. The name witness is bounded by the
transitivity of the ambient set containing the parent name. -/
namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU11121.Extension
variable {M : ZFCModel.{0}} {X N j R S p x y u W : M.obj}

def HasChild (M : ZFCModel.{0}) (R S p x y : M.obj) :=
  ∃ z, Reads M R p z y ∧ M.atPair S p (M.ordered x z)

namespace Emb.BisimTest

def OrderedIn (M : ZFCModel.{0}) (X u x y : M.obj) :=
  ∃ a, M.mem a X ∧ ∃ b, M.mem b X ∧
    IsPair M X x x a ∧ IsPair M X x y b ∧ IsPair M X a b u

theorem ordered_in_iff (tx : M.isTrans X) (mu : M.mem u X)
    (mx : M.mem x X) (my : M.mem y X) :
    OrderedIn M X u x y ↔ u = M.ordered x y := by
  constructor
  · rintro ⟨a,ma,b,mb,l,r,h⟩
    rw [(isPair_iff tx ma mb mu).mp h,(isPair_iff tx mx mx ma).mp l,
      (isPair_iff tx mx my mb).mp r]
    rfl
  · rintro rfl
    refine ⟨M.pair x x,tx _ mu _ ((M.laws.pair_spec _ _ _).mpr (.inl rfl)),M.pair x y,
      tx _ mu _ ((M.laws.pair_spec _ _ _).mpr (.inr rfl)),?_,?_,?_⟩ <;>
      exact fun _ _ => M.laws.pair_spec _ _ _

theorem ordered_test (M : ZFCModel.{0}) (u x y : Nat)
    (hu : u < 9) (hx : x < 9) (hy : y < 9) :
    Adm M (fun X v => OrderedIn M X (v u) (v x) (v y)) := by
  have l := ((member M 11 9).iff ((equal M 11 x).or (equal M 11 x))).all 11
  have r := ((member M 11 10).iff ((equal M 11 x).or (equal M 11 y))).all 11
  have h := ((member M 11 u).iff ((equal M 11 9).or (equal M 11 10))).all 11
  refine (((l.and (r.and h)).some 10).some 9).congr ?_
  intro X v
  simp (disch := omega) only [OrderedIn,IsPair,Function.update_self,Function.update_of_ne]

def ChildIn (M : ZFCModel.{0}) (X R S v : M.obj) :=
  ∃ p, M.mem p X ∧ ∃ x, M.mem x X ∧ ∃ y, M.mem y X ∧ ∃ u, M.mem u X ∧
    OrderedIn M X v p u ∧ OrderedIn M X u x y ∧
      ∃ z, M.mem z X ∧ ReadIn M X R p z y ∧ RowIn M X S p x z

theorem child_test (M : ZFCModel.{0}) :
    Adm M (fun X v => ChildIn M X (v 0) (v 1) (v 2)) := by
  have a := ordered_test M 2 3 6 (by decide) (by decide) (by decide)
  have b := ordered_test M 6 4 5 (by decide) (by decide) (by decide)
  have c := read_test M 3 7 5 (by decide) (by decide) (by decide)
  have d := row_test M 3 4 7 (by decide) (by decide) (by decide)
  exact ((((a.and (b.and ((c.and d).some 7))).some 6).some 5).some 4).some 3

theorem child_in_iff (tx : M.isTrans X) (mr : M.mem R X) (ms : M.mem S X)
    (mp : M.mem p X) (mx : M.mem x X) (my : M.mem y X)
    (mu : M.mem (M.ordered x y) X) (mv : M.mem (M.ordered p (M.ordered x y)) X) :
    ChildIn M X R S (M.ordered p (M.ordered x y)) ↔ HasChild M R S p x y := by
  constructor
  · rintro ⟨q,mq,a,ma,b,mb,u,m,l,r,z,mz,f,g⟩
    have eq := (ordered_in_iff tx mv mq m).mp l
    rw [(ordered_in_iff tx m ma mb).mp r] at eq
    obtain ⟨rfl,e⟩ := ordered_inj (M := M) eq
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) e
    exact ⟨z,(read_iff tx mr mq mz mb).mp f,(row_iff tx ms mq ma mz).mp g⟩
  · rintro ⟨z,f,g⟩
    have mz := name_mem tx my f
    exact ⟨_,mp,_,mx,_,my,_,mu,(ordered_in_iff tx mv mp mu).mpr rfl,
      (ordered_in_iff tx mu mx my).mpr rfl,_,mz,(read_iff tx mr mp mz my).mpr f,
      (row_iff tx ms mp mx mz).mpr g⟩

end Emb.BisimTest

open Emb.BisimTest

theorem Elementary.child_iff (e : Elementary M X N j) (tx : M.isTrans X) (tn : M.isTrans N)
    (mr : M.mem R X) (ms : M.mem S X) (mp : M.mem p X) (mx : M.mem x X) (my : M.mem y X)
    (mu : M.mem (M.ordered x y) X) (mv : M.mem (M.ordered p (M.ordered x y)) X) :
    HasChild M (M.app j R) (M.app j S) (M.app j p) (M.app j x) (M.app j y) ↔
      HasChild M R S p x y := by
  have t : ChildIn M X R S (M.ordered p (M.ordered x y)) ↔
      ChildIn M N (M.app j R) (M.app j S) (M.app j (M.ordered p (M.ordered x y))) :=
    e.transfer3 (child_test M) mr ms mv
  have v := (e.1.2 _ mv).1
  have u := (e.1.2 _ mu).1
  rw [e.ordered tx tn mv,e.ordered tx tn mu] at v t
  rw [e.ordered tx tn mu] at u
  exact (child_in_iff tn (e.1.2 _ mr).1 (e.1.2 _ ms).1 (e.1.2 _ mp).1
    (e.1.2 _ mx).1 (e.1.2 _ my).1 u v).symm.trans
      (t.symm.trans (child_in_iff tx mr ms mp mx my mu mv))

theorem Elementary.transitive (e : Elementary M X N j) (_tx : M.isTrans X)
    (tn : M.isTrans N) (mw : M.mem W X) (tw : M.isTrans W) :
    M.isTrans (M.app j W) := e.map_trans tn mw tw

end IU13B1.Large
