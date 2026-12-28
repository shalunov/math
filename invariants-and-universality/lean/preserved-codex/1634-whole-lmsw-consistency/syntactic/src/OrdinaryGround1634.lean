import BareAleph1634

/-! Removing the distinguished higher-cardinal constants from the
consistency hypothesis. All other symbols and the membership relation
are unchanged in the expansion. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU1634
open IU16410 (Sets ZFCModel CountableModel)
open IU11121.Forcing
namespace Syntax

def expand (M : Sets.{0}) (a b k : M.obj) : Sets.{0} :=
  { M with omegaOne := a, omegaTwo := b, K := k }

theorem expand_exists {M : Sets.{0}} (h : OrdinaryZFC M) : ∃ a b k, (expand M a b k).ZFC := by
  obtain ⟨a,ha⟩ := Bare.next_exists h (Bare.omega_ord h)
  obtain ⟨b,hb⟩ := Bare.next_exists h ha.1.1
  obtain ⟨k,hk⟩ := Bare.aleph_exists h ha.1.1
  exact ⟨a,b,k,h.ext,h.empty_spec,h.pair_spec,h.union_spec,h.power_spec,h.infinity,
    h.foundation,h.separation,h.replacement,h.application,h.choice,ha,hb,hk⟩

theorem con_expansion : Con ordinary ↔ Con zfc := by
  rw [con_iff,con_iff]
  constructor
  · rintro ⟨M,m⟩
    obtain ⟨a,b,k,h⟩ := expand_exists ((ordinary_iff _).mp m)
    exact ⟨_,(models_zfc _).mpr h⟩
  · rintro ⟨M,m⟩
    exact ⟨M,((constants_iff M).mp m).1⟩

theorem con_ordinary : Con ordinary ↔ IU16410.ConZFC := con_expansion.trans con_zfc

theorem ordinary_gch (h : Con ordinary) :
    ∃ M : ZFCModel.{0}, CountableModel M ∧ M.GCH :=
  proof_ground (con_expansion.mp h)

end Syntax

namespace Native
variable {V : ZFCModel.{0}} {P : Poset V} {G : Set V.obj} {o : V.obj}

/-- A model on the original quotient with its own aleph constants. Whether
these are the images of specific ground ordinals is a preservation question. -/
theorem expanded_quotient (c : Coded V P) (g : Generic P G) (h : o ∈ G) :
    ∃ a b k : g.Domain, (operations c g (inc g o V.omega) a b k).ZFC :=
  Syntax.expand_exists (ordinary_laws c g h)

def FullWorld (c : Coded V P) (g : Generic P G) (o : V.obj) :=
  World c g o ∧ ∃ a b k : g.Domain,
    let E := operations c g (inc g o V.omega) a b k
    E.ZFC ∧ ∃ T, NamesFilter P o T ∧ (∀ t, E.Val (g.name T) (inc g o t) (g.name t)) ∧
      ∀ x, ∃ t, E.Val (g.name T) (inc g o t) x

theorem full_world (c : Coded V P) (g : Generic P G) (h : o ∈ G) : FullWorld c g o := by
  have w := world c g h
  obtain ⟨a,b,k,l⟩ := expanded_quotient c g h
  obtain ⟨T,e,_,m,r⟩ := w.interpretation
  exact ⟨w,a,b,k,l,T,e,m,r⟩

theorem ordinary_products (h : Syntax.Con Syntax.ordinary) :
    ∃ M : ZFCModel.{0}, CountableModel M ∧ M.GCH ∧
      ∃ v : Scale M, ∃ D : Orders v, ∃ a : D.Choices,
        FullWorld D.ground_codes.m₂ a.stage.left M.empty ∧
        FullWorld D.ground_codes.last a.stage.right M.empty ∧
        FullWorld D.ground_codes.m₃ a.stage.full (M.ordered M.empty M.empty) ∧
        FullWorld D.ground_codes.reals a.minimal.left M.empty ∧
        FullWorld D.ground_codes.locks a.minimal.right (base M) ∧
        FullWorld D.ground_codes.plain a.minimal.full (M.ordered M.empty (base M)) := by
  obtain ⟨M,n,g,v,D,_,a,_⟩ := first_quotients (Syntax.con_expansion.mp h)
  obtain ⟨l,r⟩ := (a.stage.factor _ _).mp a.top₃
  obtain ⟨i,j⟩ := (a.minimal.factor _ _).mp a.top₀
  exact ⟨M,n,g,v,D,a,full_world _ _ l,full_world _ _ r,full_world _ _ a.top₃,
    full_world _ _ i,full_world _ _ j,full_world _ _ a.top₀⟩

end Native
end IU1634
