import IU8113Images
import IU8111Families

open IU16410 IU823FO IU821FO IU8111 Classical
noncomputable section
namespace IU8113
universe u
variable {M : Model.{u}} {F I : M.obj}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000


/-- Closed sets are presented by their open complements. Positivity
means the complement has an internal dyadic upper bound below one. -/
def PositiveClosed (U : Real M) := ∃ k a, a < pow k ∧ Cap U k a

def HitsAt (M : Model.{u}) (F : M.obj) (b : Real M) :=
  ∀ U : Real M, Enumerates b U → ComputableMass b U → PositiveClosed U →
    ∃ r : Real M, M.mem r.v (read M F (degree b)) ∧ ¬ OpenAt U 0 r

def MovingHits (M : Model.{u}) (F : M.obj) :=
  ∃ c : Real M, ∀ b, TLe c b → HitsAt M F b

theorem incidence_read (hf : IU882.Maps M (IU882.Deg M) (IU882.Deg M) F)
    (i : IncidenceOf M F I) (x y : Real M) :
    Member M I x y ↔ M.mem y.v (read M F (degree x)) := by
  have h := (IU882.deg_spec (M:=M) _).mpr ⟨x,rfl⟩
  apply incidence_value i ((hf.1 _).mpr ⟨_,h,rfl⟩) _ y
  intro U u
  obtain ⟨d,_,e⟩ := (hf.1 _).mp u
  obtain ⟨rfl,t⟩ := op_inj (M:=M) e
  exact t

theorem unit_content_iff (hf : IU882.Maps M (IU882.Deg M) (IU882.Deg M) F)
    (i : IncidenceOf M F I) (b : Real M) :
    (¬ Content M I b 0 1) ↔ HitsAt M F b := by
  constructor
  · rintro h U u v ⟨k,a,p,q⟩
    apply byContradiction
    intro t
    apply h
    refine ⟨k,a,p,U,?_,u,v,by rwa [zp]⟩
    intro r e
    exact not_not.mp (fun g => t ⟨r,(incidence_read hf i b r).mp e,g⟩)
  · rintro h ⟨k,a,p,U,w,u,v,q⟩
    rw [zp] at q
    obtain ⟨r,e,g⟩ := h U u v ⟨k,a,p,q⟩
    exact g (w r ((incidence_read hf i b r).mpr e))

theorem cut_iff_moving (hf : IU882.Maps M (IU882.Deg M) (IU882.Deg M) F)
    (i : IncidenceOf M F I) {r c : Real M} (d : HasCut r (Delta M I))
    (e : ∀ b, TLe c b → HasCut r (Content M I b)) :
    (¬ Delta M I 0 1) ↔ MovingHits M F := by
  have t (b : Real M) (s : TLe c b) : (¬ Delta M I 0 1) ↔ HitsAt M F b :=
    (not_congr ((d 0 1).symm.trans (e b s 0 1))).trans (unit_content_iff hf i b)
  constructor
  · exact fun h => ⟨c, fun b s => (t b s).mp h⟩
  · rintro ⟨a,p⟩
    exact (t (join a c) (join_r _ _)).mpr (p _ (join_l _ _))

theorem graph_unit_cut (ad : AD M) (hf : IU882.Maps M (IU882.Deg M) (IU882.Deg M) F) :
    ∃ I, IncidenceOf M F I ∧
      (∀ x y : Real M, Member M I x y ↔ M.mem y.v (read M F (degree x))) ∧
      ∃ r : Real M, HasCut r (Delta M I) ∧
        (∃ c : Real M, ∀ b, TLe c b → HasCut r (Content M I b)) ∧
        ((¬ Delta M I 0 1) ↔ MovingHits M F) := by
  obtain ⟨I,i,r,d,c,e⟩ := cone_content_graph_ad M ad F
  exact ⟨I,i,incidence_read hf i,r,d,⟨c,e⟩,cut_iff_moving hf i d e⟩

end IU8113
