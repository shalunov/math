import IU225OutputLocality
open IU16410 IU823FO
open IU225.OutputLocality
set_option autoImplicit false
universe u
variable {M : Model.{u}}
#check (fixed_code_output_local :
  ∀ {o : Fn M}, Inside o → ∀ {c i y : N M}, IU863.Result o c i y →
     ∃ d, ∀ (v : Fn M), Inside v → Agreement o v d →
       ∀ z, IU863.Result v c i z → z = y)
#check @IU225.OutputLocality.execution_local
#print axioms IU225.OutputLocality.Agreement
#print axioms IU225.OutputLocality.Agreement.mono
#print axioms IU225.OutputLocality.pair_bound
#print axioms IU225.OutputLocality.uniform_bound
#print axioms IU225.OutputLocality.AtBound
#print axioms IU225.OutputLocality.AtBound.mono
#print axioms IU225.OutputLocality.atBoundD
#print axioms IU225.OutputLocality.execution_local
#print axioms IU225.OutputLocality.fixed_code_output_local
