import SharpMarkedForceTruth
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B : V.obj}

abbrev sharpSat (V : ZFCModel.{0}) (B : V.obj) := sharpClassSat V.mem (sharpLiteralConstructible V B)

def sharpFNot (a : Formula) : Formula := .imp a .bot
def sharpFAnd (a b : Formula) : Formula := sharpFNot (.imp a (sharpFNot b))
def sharpFEx (a : Formula) : Formula := sharpFNot (.all (sharpFNot a))
def sharpFIff (a b : Formula) : Formula := sharpFAnd (.imp a b) (.imp b a)

theorem sharp_sat_and (s : Nat → V.obj) (a b : Formula) :
    sharpSat V B s (sharpFAnd a b) ↔ sharpSat V B s a ∧ sharpSat V B s b := by
  change (¬ (sharpSat V B s a → ¬ sharpSat V B s b)) ↔ _
  classical
  exact ⟨fun h => ⟨Classical.byContradiction fun na => h (fun ha => (na ha).elim),
      Classical.byContradiction fun nb => h (fun _ => nb)⟩,fun ⟨ha,hb⟩ h => h ha hb⟩

theorem sharp_sat_exist (s : Nat → V.obj) (a : Formula) :
    sharpSat V B s (sharpFEx a) ↔ ∃ x, sharpLiteralConstructible V B x ∧ sharpSat V B (push x s) a := by
  change (¬ ∀ x, sharpLiteralConstructible V B x → ¬ sharpSat V B (push x s) a) ↔ _
  classical
  exact ⟨fun h => Classical.byContradiction (fun no => h (fun x xc xx => no ⟨x,xc,xx⟩)),
    fun ⟨x,xc,xx⟩ h => h x xc xx⟩

theorem sharp_sat_iff (s : Nat → V.obj) (a b : Formula) :
    sharpSat V B s (sharpFIff a b) ↔ (sharpSat V B s a ↔ sharpSat V B s b) :=
  (sharp_sat_and s _ _).trans ⟨fun ⟨h,j⟩ => ⟨h,j⟩,fun h => ⟨h.mp,h.mpr⟩⟩

theorem sharp_sat_bounded (s : Nat → V.obj) (a : SharpBoundedFormula)
    (sc : ∀ n, sharpLiteralConstructible V B (s n)) :
    sharpSat V B s a.compile ↔ a.sat V s :=
  a.absolute _ (sharp_literal_constructible_transitive V B) s sc

def sharpFTrans (u : Nat) : Formula :=
  (SharpBoundedFormula.allMem u (.allMem 0 (.mem 0 (u+2)))).compile

theorem sharp_sat_trans (s : Nat → V.obj) (u : Nat)
    (sc : ∀ n, sharpLiteralConstructible V B (s n)) :
    sharpSat V B s (sharpFTrans u) ↔ V.isTrans (s u) :=
  sharp_sat_bounded s _ sc

def sharpFProduct (a b r : Nat) : Formula :=
  .all (sharpFIff (.mem 0 (r+1))
    ((sharpBProduct.rename (sharpPruneForwardSlots 0 (a+1) (b+1) 0 0 0 0 0)).compile))

theorem sharp_sat_product (s : Nat → V.obj) (a b r : Nat)
    (sc : ∀ n, sharpLiteralConstructible V B (s n)) :
    sharpSat V B s (sharpFProduct a b r) ↔ V.Product (s a) (s b) (s r) := by
  let t (z : V.obj) := push z s
  have check (z : V.obj) (zc : sharpLiteralConstructible V B z) :
      sharpSat V B (t z) (sharpFIff (.mem 0 (r+1))
        ((sharpBProduct.rename (sharpPruneForwardSlots 0 (a+1) (b+1) 0 0 0 0 0)).compile)) ↔
      (V.mem z (s r) ↔ ∃ x y, V.mem x (s a) ∧ V.mem y (s b) ∧ z = V.ordered x y) := by
    have tc (n : Nat) : sharpLiteralConstructible V B (t z n) := by
      cases n with | zero => exact zc | succ n => exact sc n
    rw [sharp_sat_iff,sharp_sat_bounded _ _ tc,SharpBoundedFormula.rename_sat,sharp_prune_slots_read]
    exact iff_congr Iff.rfl (sharp_bproduct_sat z (s a) (s b))
  constructor
  · intro h z
    constructor
    · intro zr
      have zc := sharp_literal_constructible_transitive V B _ _ (sc r) zr
      exact ((check z zc).mp (h z zc)).mp zr
    · rintro ⟨x,y,xa,yb,rfl⟩
      have tr := sharp_literal_constructible_transitive V B
      have zc := sharp_marked_ordered (tr _ _ (sc a) xa) (tr _ _ (sc b) yb)
      exact ((check _ zc).mp (h _ zc)).mpr ⟨x,y,xa,yb,rfl⟩
  · intro h z zc
    exact (check z zc).mpr (h z)

end IU13B2.Dyadic.InternalTree.Loom
