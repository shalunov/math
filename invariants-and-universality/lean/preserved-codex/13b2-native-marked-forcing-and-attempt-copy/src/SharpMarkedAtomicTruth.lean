import SharpCertificateNormalize
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}

theorem sharp_marked_matches_absolute (M : Presentation O)
    {B p x y : V.obj}
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    (xc : sharpLiteralConstructible V B x) (yc : sharpLiteralConstructible V B y) (pv : O.valid p) :
    Matches O p x y ↔ ∃ K, sharpLiteralConstructible V B K ∧
      sharpMarkedCertificate (O := O) B K ∧ Triples O K p x y := by
  constructor
  · intro h
    obtain ⟨c,hc,ct⟩ := sharp_matches_normalizes M pv h
    obtain ⟨K,kc,kh,kt⟩ := sharp_marked_original_coded_row M pc lc xc yc hc ct
    exact ⟨K,kc,(sharp_marked_certificate_absolute M pc kc).mpr kh,kt⟩
  · rintro ⟨K,kc,kh,t⟩
    exact Matches.coded ⟨pv,pv,O.refl p pv⟩ ((sharp_marked_certificate_absolute M pc kc).mp kh) t

theorem sharp_marked_inName_absolute (M : Presentation O)
    {B p x y : V.obj}
    (pc : sharpLiteralConstructible V B M.carrier) (lc : sharpLiteralConstructible V B M.edges)
    (xc : sharpLiteralConstructible V B x) (yc : sharpLiteralConstructible V B y) (pv : O.valid p) :
    InName O p x y ↔ ∃ b K, sharpLiteralConstructible V B b ∧ sharpLiteralConstructible V B K ∧
      IU11121.Forcing.Entry O p b y ∧ sharpMarkedCertificate (O := O) B K ∧ Triples O K p x b := by
  constructor
  · rintro ⟨b,ent,ma⟩
    have bc := (sharp_marked_entry_witness yc ent).1
    obtain ⟨K,kc,kH,t⟩ := (sharp_marked_matches_absolute M pc lc xc bc pv).mp ma
    exact ⟨b,K,bc,kc,ent,kH,t⟩
  · rintro ⟨b,K,bc,kc,ent,kH,t⟩
    exact ⟨b,ent,(sharp_marked_matches_absolute M pc lc xc bc pv).mpr ⟨K,kc,kH,t⟩⟩

theorem sharp_marked_atomic_equality_truth (M : Presentation O) (g : Generic O S)
    {B x y : V.obj} (pc : sharpLiteralConstructible V B M.carrier)
    (lc : sharpLiteralConstructible V B M.edges)
    (xc : sharpLiteralConstructible V B x) (yc : sharpLiteralConstructible V B y) :
    g.name x = g.name y ↔
      ∃ p K, S p ∧ sharpLiteralConstructible V B K ∧
        sharpMarkedCertificate (O := O) B K ∧ Triples O K p x y := by
  rw [Generic.name_eq]
  change (∃ p, S p ∧ Matches O p x y) ↔ _
  constructor
  · rintro ⟨p,h,ma⟩
    obtain ⟨K,kc,c,t⟩ := (sharp_marked_matches_absolute M pc lc xc yc (g.valid p h)).mp ma
    exact ⟨p,K,h,kc,c,t⟩
  · rintro ⟨p,K,h,kc,c,t⟩
    exact ⟨p,h,(sharp_marked_matches_absolute M pc lc xc yc (g.valid p h)).mpr ⟨K,kc,c,t⟩⟩

theorem sharp_marked_atomic_membership_truth (M : Presentation O) (g : Generic O S)
    {B x y : V.obj} (pc : sharpLiteralConstructible V B M.carrier)
    (lc : sharpLiteralConstructible V B M.edges)
    (xc : sharpLiteralConstructible V B x) (yc : sharpLiteralConstructible V B y) :
    (extension M g).mem (g.name x) (g.name y) ↔
      ∃ p b K, S p ∧ sharpLiteralConstructible V B b ∧ sharpLiteralConstructible V B K ∧
        IU11121.Forcing.Entry O p b y ∧ sharpMarkedCertificate (O := O) B K ∧ Triples O K p x b := by
  have iff₀ := g.truth (push x (V.env y)) (.mem 0 1)
  change (extension M g).mem (g.name x) (g.name y) ↔ (∃ p, S p ∧ InName O p x y) at iff₀
  rw [iff₀]
  constructor
  · rintro ⟨p,h,ma⟩
    obtain ⟨b,K,bc,kc,ent,c,t⟩ := (sharp_marked_inName_absolute M pc lc xc yc (g.valid p h)).mp ma
    exact ⟨p,b,K,h,bc,kc,ent,c,t⟩
  · rintro ⟨p,b,K,h,bc,kc,e,c,t⟩
    exact ⟨p,h,(sharp_marked_inName_absolute M pc lc xc yc (g.valid p h)).mpr ⟨b,K,bc,kc,e,c,t⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
