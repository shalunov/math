import Predecessor.ModelPrograms

/-! The minimum only quantifies over degrees in the given model.
An element of its degree domain is represented by an actual name. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal.Shifted (AE NearFull dense_cylinder random_ae)
open FirstJump.Prescribed.Internal (OneGeneric)
noncomputable section
namespace LeastPred.Internal
open Classical Computes
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A G R V Z X Y : Real M} {i j k e w : N M}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4800


def Below (u v : M.obj) : Prop :=
  ∃ U V : Real M, degree U = u ∧ degree V = v ∧ TLe U V

theorem below_iff : Below (degree X) (degree Y) ↔ TLe X Y := by
  constructor
  · rintro ⟨U,V,u,v,l⟩
    exact ((degree_eq U X).mp u).2.trans (l.trans ((degree_eq V Y).mp v).1)
  exact fun l => ⟨X,Y,rfl,rfl,l⟩

def Base (a x v : M.obj) := Below (M:=M) a v ∧
  ∃ V Z : Real M, degree V = v ∧ MartinLof V Z ∧ degree (join V Z) = x

theorem base_iff {a x : M.obj} :
    Base (M:=M) a x (degree V) ↔ Below (M:=M) a (degree V) ∧
      ∃ Z, MartinLof V Z ∧ degree (join V Z) = x := by
  constructor
  · rintro ⟨l,U,Z,e,r,q⟩
    obtain ⟨p,t⟩ := (degree_eq U V).mp e
    have d : degree (join V Z) = degree (join U Z) := by
      apply (degree_eq _ _).mpr
      exact ⟨join_le (t.trans (join_l _ _)) (join_r _ _),
        join_le (p.trans (join_l _ _)) (join_r _ _)⟩
    exact ⟨l,Z,fun f W u => r f W (Computes.trans t u),d.trans q⟩
  rintro ⟨l,Z,r,q⟩
  exact ⟨l,V,Z,rfl,r,q⟩

def Least (a x y : M.obj) := Base (M:=M) a x y ∧
  ∀ v, Base (M:=M) a x v → Below (M:=M) y v

theorem least_unique {a x y z : M.obj} (p : Least (M:=M) a x y) (q : Least (M:=M) a x z) :
    y = z := by
  obtain ⟨Y,_,rfl,_⟩ := p.1.2
  obtain ⟨Z,_,rfl,_⟩ := q.1.2
  exact (degree_eq _ _).mpr ⟨below_iff.mp (p.2 _ q.1),below_iff.mp (q.2 _ p.1)⟩

theorem least_of_recovers (h : Recovers A G R) (r : MartinLof (join A G) R) :
    Least (M:=M) (degree A) (degree (input A G R)) (degree (join A G)) := by
  refine ⟨⟨below_iff.mpr (join_l _ _),_,R,rfl,r,rfl⟩,?_⟩
  rintro _ ⟨l,V,Z,rfl,s,e⟩
  have a := below_iff.mp l
  have t := join_le a (TLe.refl _)
  obtain ⟨p,q⟩ := (degree_eq _ _).mp e
  have g : TLe G (input A V Z) := (join_r _ _).trans ((join_l _ _).trans
    (q.trans (join_le ((join_r _ _).trans (join_l _ _)) (join_r _ _))))
  have z : MartinLof (join A V) Z := fun f W u => s f W (Computes.trans t u)
  have u := h V Z ((join_l _ _).trans p) ((join_r _ _).trans p) z g
  exact below_iff.mpr (join_le a (u.trans t))

theorem simultaneous_least (p : AE (Recovers A G)) :
    AE (fun R => Recovers A G R ∧
      Least (M:=M) (degree A) (degree (input A G R)) (degree (join A G))) :=
  (p.both (random_ae (join A G))).mono fun _ h => ⟨h.1,least_of_recovers h.1 h.2⟩

end LeastPred.Internal
