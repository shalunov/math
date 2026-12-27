import IU13BLFrozen

/-! Convert a genuinely intermediate Σ¹₂ definition into the final
model's first-order early-stage test. Universals transfer by the rank
argument. A localizing code for an existential real cannot be used by
a different Baire witness outside the intermediate model. -/
namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
variable {M E : ZFCModel.{0}} (e : Inclusion M E)
  {F d k r x y a b n s t p q z u v i j W : M.obj}
open IU16410.ZFCModel.Columns13B1 IU13B1.Reflection
variable {B A S α h P : M.obj}
variable {V D β : E.obj}

def RowsAt (e : Inclusion M E) (V β : E.obj) :=
  ∀ c, Occurs E V β c ↔ ∃ r, real M r ∧ e.j r = c

theorem early_image (N : Numbering M k) (ph : Pairing M h)
    (rows : RowsAt e V β) :
    Early E E.omega V β (e.j h) (e.j k) (e.j r) (e.j x) (e.j y) ↔ Possible M k r x y := by
  constructor
  · rintro ⟨a,c,m,b,i,u⟩
    obtain ⟨v,_,rfl⟩ := (rows _).mp i
    obtain ⟨g,mg,rfl⟩ := bcode_old e ph m b
    exact ⟨_,mg,(universal_image e N).mp u⟩
  · rintro ⟨a,m,b⟩
    obtain ⟨r,hr,c⟩ := bcode_exists ph m
    exact ⟨_,_,omega_map_image e m,bcode_image e ph m c,
      (rows _).mpr ⟨_,hr,rfl⟩,(universal_image e N).mpr b⟩

theorem stage_code (N : Numbering M k) (ph : Pairing M h) (rows : RowsAt e V β)
    (agree : ∀ x y, real M x → real M y → (E.atPair D (e.j x) (e.j y) ↔ M.atPair A x y))
    (defn : SigmaTwo M A) :
    ∃ r, FitsStage E E.omega V (e.j h) (e.j k) D β r := by
  obtain ⟨_,o,g⟩ := defn
  obtain ⟨r,hr,j⟩ := defines_code N o g
  refine ⟨_,(rows _).mpr ⟨r,hr,rfl⟩,?_⟩
  intro x y mx my
  obtain ⟨a,ma,rfl⟩ := (rows _).mp mx
  obtain ⟨b,mb,rfl⟩ := (rows _).mp my
  exact (agree a b ma mb).trans ((j a b ma mb).trans (early_image e N ph rows).symm)

end IU13B.ModelBT.Wadge.Projective
