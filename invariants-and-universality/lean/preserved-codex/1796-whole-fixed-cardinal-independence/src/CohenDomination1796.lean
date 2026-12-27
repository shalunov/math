import PullFamily1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

def Domination (M : ZFCModel.{0}) :=
  ∀ A, Below M A → ∃ Y, Below M Y ∧ Dominates M A Y

theorem first_below (M : ZFCModel.{0}) (gch : M.GCH) : Below M M.omegaOne := by
  obtain ⟨b,n,t⟩ := gch _ ⟨M.omega_card,.inl rfl⟩
  have j := M.laws.omegaOne_spec.2.2 b n.1 n.2.1
  refine ((omega_below M).pow gch).mono (ZFCModel.trans (sub_bound ?_) (sym_bound t))
  rcases j with rfl|j
  · exact fun _ e => e
  · exact n.1.1.1 _ j

theorem cohen_domination (E : CohenExtension.{0}) (raw : E.relationNames) (pr : E.Preserves) :
    Domination E.extension := by
  let V := E.ground
  let N := E.extension
  intro A small
  obtain ⟨a,ha,j⟩ := small
  rw [← pr.K] at ha
  obtain ⟨u,hu,rfl⟩ := (E.membership _ _).mp ha
  obtain ⟨Y,w⟩ := V.map_space u V.omegaOne
  have us : Below V u := ⟨u,hu,V.refl_bound _⟩
  obtain ⟨b,hb,yb⟩ := us.space (first_below V E.gch) E.gch w
  have t : Below N (E.includeGround Y) :=
    ⟨_,pr.K ▸ (E.lift_mem _ _).mpr hb,E.lift_bound yb⟩
  have d : Dominates N (E.includeGround u) (E.includeGround Y) := by
    unfold Dominates
    rw [← pr.omegaOne]
    constructor
    · intro y hy
      obtain ⟨g,hg,rfl⟩ := (E.membership _ _).mp hy
      exact (E.lift_map ((w _).mp hg)).1
    intro f hf
    obtain ⟨g,hg,k⟩ := ground_majorant E.toGenericPair raw hf
    exact ⟨_,(E.lift_mem _ _).mpr ((w _).mpr hg),k⟩
  obtain ⟨Z,bZ,m⟩ := pull_majorants j d
  exact ⟨Z,t.mono bZ,m⟩

end IU1796.Lower
