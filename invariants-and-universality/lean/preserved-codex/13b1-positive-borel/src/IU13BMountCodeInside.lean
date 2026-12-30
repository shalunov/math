import IU13BMountFunctional
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

namespace HullCode
variable {f h b c d t' v' w' I' : M.obj}

def ArgsIn (M : ZFCModel.{0}) (P I q t : M.obj) :=
  (∀ i, M.mem i P → ∀ d, M.mem d P → graphIn M P q i d →
    ∃ v, M.mem v P ∧ graphIn M P I d v ∧ graphIn M P t i v) ∧
  ∀ i, M.mem i P → ∀ v, M.mem v P → graphIn M P t i v →
    ∃ d, M.mem d P ∧ graphIn M P q i d ∧ graphIn M P I d v

theorem args_iff (h : M.isTrans P) (ip : M.mem I P) (qp : M.mem q P) (tp : M.mem t P) :
    ArgsIn M P I q t ↔ Arguments M I q t := by
  constructor
  · intro a
    constructor
    · intro i d e
      have u := arg_left h qp e
      have v := edge_mem h qp e
      obtain ⟨w,z,p,r⟩ := a.1 _ u _ v ((graphIn_iff h qp u v).mpr e)
      exact ⟨w,(graphIn_iff h ip v z).mp p,(graphIn_iff h tp u z).mp r⟩
    intro i w e
    have u := arg_left h tp e
    have v := edge_mem h tp e
    obtain ⟨d,z,p,r⟩ := a.2 _ u _ v ((graphIn_iff h tp u v).mpr e)
    exact ⟨d,(graphIn_iff h qp u z).mp p,(graphIn_iff h ip z v).mp r⟩
  intro a
  constructor
  · intro i u d v e
    obtain ⟨w,p,r⟩ := a.1 _ _ ((graphIn_iff h qp u v).mp e)
    have z := edge_mem h ip p
    exact ⟨w,z,(graphIn_iff h ip v z).mpr p,(graphIn_iff h tp u z).mpr r⟩
  intro i u w v e
  obtain ⟨d,p,r⟩ := a.2 _ _ ((graphIn_iff h tp u v).mp e)
  have z := edge_mem h qp p
  exact ⟨d,z,(graphIn_iff h qp u z).mpr p,(graphIn_iff h ip z v).mpr r⟩

def CheckedIn (M : ZFCModel.{0}) (P B K I : M.obj) :=
  ∀ c, M.mem c P → ∀ y, M.mem y P → graphIn M P I c y → M.mem c B ∧
    ∃ b, M.mem b P ∧ ∃ q, M.mem q P ∧ ∃ t, M.mem t P ∧ ∃ k, M.mem k P ∧
      OrderedIn M P c b q ∧ OrderedIn M P k b t ∧ graphIn M P K k y ∧ ArgsIn M P I q t

theorem checked_iff (h : M.isTrans P) (kp : M.mem K P) (ip : M.mem I P) :
    CheckedIn M P B K I ↔ Checked M B K I := by
  constructor
  · intro a c y e
    have u := arg_left h ip e
    have v := edge_mem h ip e
    obtain ⟨cb,b,w,q,z,t,d,k,f,o,o',g,l⟩ := a _ u _ v ((graphIn_iff h ip u v).mpr e)
    exact ⟨cb,b,q,t,k,(ordered_in_iff h u w z).mp o,(ordered_in_iff h f w d).mp o',
      (graphIn_iff h kp f v).mp g,(args_iff h ip z d).mp l⟩
  intro a c u y v e
  obtain ⟨cb,b,q,t,_,rfl,rfl,g,l⟩ := a _ _ ((graphIn_iff h ip u v).mp e)
  have k := arg_left h kp g
  obtain ⟨w,z⟩ := components h u
  have d := (components h k).2
  exact ⟨cb,b,w,q,z,t,d,_,k,(ordered_in_iff h u w z).mpr rfl,(ordered_in_iff h k w d).mpr rfl,
    (graphIn_iff h kp k v).mpr g,(args_iff h ip z d).mpr l⟩
end HullCode
end IU13B1.Neeman
