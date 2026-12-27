import IU8113Images
import IU8111Families
open IU823FO IU8111 IU882
universe u
#check (IU8111.cone_content_graph_ad.{u} :
  ∀ M : Model.{u}, AD M → ∀ G : M.obj, ∃ F : M.obj, IncidenceOf M G F ∧
    ∃ r : Real M, HasCut r (Delta M F) ∧
      ∃ c : Real M, ∀ b, TLe c b → HasCut r (Content M F b))
#check (IU8113.push_iff_images.{u} :
  ∀ {M : Model.{u}} {F : M.obj}, AD M → Maps M (Deg M) (Deg M) F →
    (IU8113.PushCoin M F ↔ IU8113.FullImages M F))
#check IU8113.images_of_martin_1_2
#check IU8113.fixed_oracle_closed
#check IU8111.incidence_value
