import IU8111Scope

/-! Turn an actual family graph into its incidence set. Each index is
the whole degree object. No simultaneous choice of representatives. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace IU8111
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {t v : Γ → Fn M}


def IncidenceOf (M : Model.{u}) (G F : M.obj) :=
  ∀ x y : Real M, Member M F x y ↔ ∃ U, M.atPair G (degree x) U ∧ M.mem y.v U

theorem incidence_set (M : Model.{u}) (G : M.obj) :
    ∃ F : M.obj, IncidenceOf M G F := by
  obtain ⟨D,_,d,_⟩ := quotient M
  let B := M.sUnion (M.pair D (M.power M.omega))
  let P := fun z => ∃ U, M.atPair G (firstObj M z) U ∧ M.mem (secondObj M z) U
  have dp : IU823FO.D (base M) P := by
    apply IU823FO.D.ex
    let z := V.root M
    exact ((((fstD z).up.ord (V.last _)).mem (V.const G)).and
      ((sndD z).up.mem (V.last _)))
  obtain ⟨F,t⟩ := sep (M.power (M.power B)) dp
  refine ⟨F,fun x y => ?_⟩
  have a : M.mem (degree x) B :=
    (M.union_spec _ _).mpr ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),(d _).mpr ⟨x,rfl⟩⟩
  have b : M.mem y.v B :=
    (M.union_spec _ _).mpr ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),(M.power_spec _ _).mpr y.sub⟩
  refine (t _).trans ((and_iff_right (pair_bound a b)).trans ?_)
  simp only [P,fst_pair,snd_pair]

theorem incidence_value {G F U : M.obj} {x : Real M}
    (i : IncidenceOf M G F) (g : M.atPair G (degree x) U)
    (one : ∀ V, M.atPair G (degree x) V → V = U) (y : Real M) :
    Member M F x y ↔ M.mem y.v U := by
  refine ⟨?_,fun w => (i x y).mpr ⟨U,g,w⟩⟩
  intro w
  obtain ⟨V,h,r⟩ := (i x y).mp w
  rwa [one V h] at r

theorem cone_content_graph_ad (M : Model.{u}) (ad : AD M) (G : M.obj) :
    ∃ F : M.obj, IncidenceOf M G F ∧
      ∃ r : Real M, HasCut r (Delta M F) ∧
        ∃ c : Real M, ∀ b, TLe c b → HasCut r (Content M F b) := by
  obtain ⟨F,v⟩ := incidence_set M G
  exact ⟨F,v,cone_content_internal_ad M ad F⟩
end IU8111
