import IU881Full
/-! Turn the two independent translated rows into a single fixed
positive-success computation, enumerating a frozen internal lower cone. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}


def fixedProgram (M : Model.{u}) :=
  ∃ (p c : Real M) (i : N M), ¬ TLe c p ∧
    ¬ Fair M (fun y => ¬ RunsAt M (join p y) i c)

theorem avoid_computation (ad : AD M) (absent : ¬ fixedProgram M)
    (p c : Real M) (ne : ¬ TLe c p) :
    Fair M fun y => ¬ TLe c (join p y) := by
  let r := fun i : N M => fun y => ¬ RunsAt M (join p y) i c
  have d : dataD r := fun a b => (runsAtD (joinV (RV.const _) b) a (RV.const _)).neg
  have all (i) : Fair M (r i) :=
    Classical.byContradiction fun t => absent ⟨p,c,i,ne,t⟩
  apply (fair_all ad d all).mono
  intro y e u
  obtain ⟨_,n,k,P,F,_,hk,_,h,g⟩ := (IU823FO.Machine.degree_order_iff _ _).mp u
  exact e (cp k (tab n (val M P))) ⟨n,k,P,F,rfl,hk,fun j hj => (h _ hj).2,g⟩

theorem avoid_external (ad : AD M) (absent : ¬ fixedProgram M) (p r : Real M) :
    Fair M fun y => ¬ extra M (degree p) (degree r) (degree (join p y)) := by
  let q := fun i : N M => fun y => TLe (downReal M r i) p ∨
    ¬ TLe (downReal M r i) (join p y)
  have d : dataD q := by
    intro Γ A i x u v
    unfold q
    have g := downV (RV.const r) u
    repeat' first | with_reducible apply joinV | fs881
    all_goals exact g
  have all (i) : Fair M (q i) := by
    by_cases e : TLe (downReal M r i) p
    · exact (fair_true M).mono (fun _ _ => .inl e)
    · exact (avoid_computation ad absent p _ e).mono fun _ t => .inr t
  apply (fair_all ad d all).mono
  rintro y h ⟨t,u,v,ne⟩
  obtain ⟨x,_,rfl,_,_⟩ := show below M t (degree r) from u
  obtain ⟨i,rfl⟩ := down_surj ((below_deg _ _).mp u)
  exact ne ((below_deg _ _).mpr ((h i).resolve_right fun no => no ((below_deg _ _).mp v)))

theorem common_program (ad : AD M) (h : commonLower M) : fixedProgram M := by
  obtain ⟨p,q,e⟩ := h
  let P := fun x y => extra M (degree q) (degree (join p x)) (degree (join q y))
  have d : binaryD P := by
    intro Γ A x y u v
    unfold P extra
    apply D.ex; apply D.and
    · exact belowD (V.last _) (V.degree (joinV (RV.const _) u.up))
    apply D.and
    · exact belowD (V.last _) (V.degree (joinV (RV.const _) v.up))
    · exact (belowD (V.last _) (V.const _)).neg
  obtain ⟨x,t⟩ := realize (sections ad d ((rows_joint P).mp (e q)))
  apply Classical.byContradiction
  intro no
  exact proper M ((t.inter (avoid_external ad no q (join p x))).mono fun _ a => a.2 a.1)

theorem constant_program (ad : AD M) (h : newConstant M) : fixedProgram M := by
  obtain ⟨c,p,u,e⟩ := h
  apply Classical.byContradiction
  intro no
  exact proper M ((e.inter (avoid_computation ad no p c u)).mono fun _ a => a.2 a.1)

end IU881.Freeze
