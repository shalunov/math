import B2CountableRun
import B2RegisterMatch
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

open IU13B1.Large

/-- Three specific unresolved alternatives on the designated syntax,
without adding any external well-foundedness or large-cardinal premise. -/
def residual (V : ZFCModel.{0}) (θ : SilverLanguage.Formula (Fin 2)) :=
  (silverHolds V (silverEvery θ) ∧ missingGround V θ) ∨
    ∃ δ, Woodin V δ ∧ V.mem V.omegaTwo δ ∧ V.sub V.omegaOne δ ∧
      ((∃ x, badWitness V θ x) ∨
        (silverHolds V (silverEvery θ) ∧
          ∃ R U, signedPayoff V R ∧ signedPayoff V U ∧
            bothProjections V R ∧ bothProjections V U ∧ (noTable V R ∨ noTable V U)))

theorem relative_reduction (θ : SilverLanguage.Formula (Fin 2))
    (s : IU16410.Consistent (fun V => (∃ δ, Woodin V δ) ∧ silverHolds V (silverEvery θ))) :
    IU16410.Consistent IU13B.ModelBT.Conclusion ∨
      ∃ V : ZFCModel.{0}, Countable V.obj ∧ (∃ δ, Woodin V δ) ∧ residual V θ := by
  obtain ⟨V,c,h,δ,a,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    w,b,m,n,_,q⟩ := countable_run_analysis θ s
  rcases q with t|t|t|t
  · exact .inl ⟨_,t⟩
  · exact .inr ⟨V,c,⟨δ,a⟩,.inl ⟨h,t⟩⟩
  · obtain ⟨x,_,_,_,_,_,_,_,_,k⟩ := t
    exact .inr ⟨_,n,⟨_,w⟩,.inr ⟨_,w,b,m,.inl ⟨x,k⟩⟩⟩
  obtain ⟨l,_,_,_,_,R,U,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,r,u,d,e,z⟩ := t
  exact .inr ⟨_,n,⟨_,w⟩,.inr ⟨_,w,b,m,.inr ⟨l,R,U,r,u,d,e,z⟩⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
