import Relative824
import IU222ActualRelativeBind
import IU4101Initial
set_option autoImplicit false
set_option relaxedAutoImplicit false
open IU823FO IU222FO.ActualRelative
#check @IU4101.Initial
#check @IU4101.Initial.matrixUp
#check @IU4101.Initial.valAbs
#check @Brief824.ZF.succ_iff
#check @Brief824.Relative.real_code_inner_model
#check @Brief824.Relative.real_inner_zfc
#check @IU222FO.ActualRelative.compare
#check @innerGraph
#check @actual_inner_zfc
#check @IU222FO.GraphRealFacade.characteristicGraph
#check @compare_graph
#check @compare_parameter
#check @IU4102.omega
#print IU4102.induct
open IU222FO.GraphRealFacade
section
variable {M : Model} (p : Real M)
#check Brief824.Relative.embedding (zfRead M) (characteristicGraph p)
#check Brief824.Relative.parameter (zfRead M) (parameter_real p)
#check Brief824.Relative.real_inner_zfc (zfRead M) (parameter_real p)
variable (cp : Brief824.code (withRead M) (characteristicGraph p))
#check Brief824.Relative.real_code_inner_model (zfRead M) cp
end
