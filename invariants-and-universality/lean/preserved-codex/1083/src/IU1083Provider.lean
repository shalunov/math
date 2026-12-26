import IU1083Specialization
import IUFixed1082

set_option pp.fullNames true
set_option pp.universes true
#print IU1082.Conventional.ModelsFixed
#print IU1082.Conventional.fixedZFC1082
#print IU1082.Conventional.parts1082
#check IU1082.Conventional.fixedZFC1082_closed
#check IU1082.Conventional.ctm_of_modelsFixed
#check IU1082.CTM.extension_unique
#check IU1083.FO.realization_iff
#check IU1083.printed_model_dependence_10_8_3
#print axioms IU1082.Conventional.ctm_of_modelsFixed

namespace IU1083.FO
open IU1082 IU1082.Conventional IUActualGroundForcing

theorem same_stage {M : Z} (h : ModelsFixed M) :
    (ctm_of_modelsFixed h).random = (ctm_of_modelsFixed h).toRandomFragment.stage := rfl

end IU1083.FO
