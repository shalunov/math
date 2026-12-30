import IU13BNativeRule5StretchPredicate
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
namespace IU13B1.RankClock
open Rule5.Scope

/-- The graph form of the preflight body. The final nonempty retained
value determines the arity even though the preflight body omits q.
For an arbitrary successor level use BoundMove with a compressed stack. -/
def ScopedCanonicalPackedStrengthNames (V : ZFCModel.{0})
    (U Low Ω Par Var largest i a K α E PowerP Child Masks EncName namedδ δ : V.obj) :=
  GraphStrength V U Low Ω Par Var largest i a K α E PowerP Child Masks EncName namedδ δ

theorem native_scoped_canonical_packed_strength_names_code
    (Low Ω Par Var largest i a K α E PowerP Child Masks EncName namedδ δ : Nat) :
    codesIn (fun V U r => ScopedCanonicalPackedStrengthNames V U (r Low) (r Ω) (r Par)
      (r Var) (r largest) (r i) (r a) (r K) (r α) (r E) (r PowerP) (r Child)
      (r Masks) (r EncName) (r namedδ) (r δ)) :=
  GraphStrength_code Low Ω Par Var largest i a K α E PowerP Child Masks EncName namedδ δ

end IU13B1.RankClock
