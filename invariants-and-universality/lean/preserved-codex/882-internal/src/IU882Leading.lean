import IU882Avoid
import IU823Scope
open IU16410 IU823FO Classical
noncomputable section
namespace IU882
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

variable {Γ : Type u} {A : Ctx M Γ} {a b : Γ → M.obj}
theorem dBelow (h : V A a) (k : V A b) :
    D A (fun t => Below M (a t) (b t)) := by
  unfold Below; iq

def ideal (M : Model.{u}) (d : M.obj) :=
  collect M fun x => M.mem x (Deg M) ∧ Below M x d

theorem ideal_spec (d x) :
    M.mem x (ideal M d) ↔ M.mem x (Deg M) ∧ Below M x d :=
  collect_spec _ (sep (Deg M) (dBelow (V.root M) (V.const d))) _

theorem ideal_mem (x y : Real M) :
    M.mem (degree x) (ideal M (degree y)) ↔ TLe x y := by
  rw [ideal_spec,below_iff,and_iff_right ((deg_spec _).mpr ⟨_,rfl⟩)]

theorem vIdeal (h : V A a) : V A (fun t => ideal M (a t)) := by
  apply V.spec (r:=fun t s => ∀ z, M.mem z s ↔ M.mem z (Deg M) ∧ Below M z (a t))
  · apply D.all
    exact ((V.last _).mem (V.last _).up).iff (((V.last _).mem (V.const _)).and
      (dBelow (V.last _) h.up.up))
  · exact fun t s => ⟨fun l => M.ext _ _ fun z => (l z).trans (ideal_spec _ _).symm,
      by rintro rfl; exact ideal_spec _⟩

/-- The field is the actual lower cone under the first output. This is
a direct application of the public arbitrary-model ideal theorem. -/
theorem dominates (ad : AD M) (F : M.obj → M.obj) (d : V (base M) F)
    (m : ∀ z, M.mem z (Deg M) → M.mem (F z) (Deg M))
    (h : ∀ r : Real M, ∃ b : Real M, ∀ x, TLe b x → Below M (degree r) (F (degree x))) :
    ∃ b : Real M, ∀ x, TLe b x → Below M (degree x) (F (degree x)) := by
  let I := fun x : Real M => ideal M (F (degree x))
  have vd : V (base M) (fun t => F (degree (view M t))) := by
    obtain ⟨r,hr⟩ := replace (Deg M) ((V.root _).ord d)
    have a : GraphOn M (Deg M) r F := hr
    have eq : (fun t => F (degree (view M t))) =
        fun t => read M r (degree (view M t)) :=
      funext fun _ => (at_read a ((deg_spec _).mpr ⟨_,rfl⟩)).symm
    rw [eq]
    exact (V.const _).rd (V.degree (RV.view (V.root M)))
  have fdI : Field I := real_range (fun x => M.ordered x.v (I x))
    ((RV.view (V.root M)).v.ord (vIdeal vd))
  have reps (x : Real M) := (deg_spec _).mp (m _ ((deg_spec _).mpr ⟨x,rfl⟩))
  have r : ∃ c : Real M, ∀ x, TLe c x → M.mem (degree x) (I x) := by
    apply printed_eventual_membership_8_2_3 M ad I fdI
    · exact fun _ _ l => (deg_spec _).mp ((ideal_spec _ _).mp l).1
    · intro x
      obtain ⟨y,e⟩ := reps x
      exact ⟨y,by unfold I; rw [e,ideal_mem]; exact TLe.refl _⟩
    · intro x a b l k
      obtain ⟨y,e⟩ := reps x
      unfold I at *
      rw [e,ideal_mem] at k ⊢
      exact l.trans k
    · intro x a b l k
      obtain ⟨y,e⟩ := reps x
      unfold I at *
      rw [e,ideal_mem] at l k ⊢
      exact join_le l k
    · intro r
      obtain ⟨b,k⟩ := h r
      exact ⟨b,fun x hx => (ideal_spec _ _).mpr ⟨(deg_spec _).mpr ⟨_,rfl⟩,k x hx⟩⟩
  obtain ⟨b,k⟩ := r
  exact ⟨b,fun x l => ((ideal_spec _ _).mp (k x l)).2⟩

def mid (M : Model.{u}) (x : M.obj) := First M (Second M x)
def Hits (M : Model.{u}) (G d q : M.obj) :=
  ∃ e, Below M e d ∧ mid M (read M G e) = q

theorem dHits (G) (h : V A a) (k : V A b) :
    D A (fun t => Hits M G (a t) (b t)) := by
  apply D.ex
  exact (dBelow (V.last _) h.up).and
    ((vFirst (vSecond ((V.const G).rd (V.last _)))).eq k.up)

theorem miss {K} (cat : CategoryQ M K) (kc : Commutes M K)
    (G d) (hd : M.mem d (Deg M)) : Big M K fun q => ¬ Hits M G d q := by
  obtain ⟨x,rfl⟩ := (deg_spec _).mp hd
  let P := fun i q => ∃ y : Real M, Gives x y i ∧ mid M (read M G (degree y)) = q
  have a := avoids_enum cat.1 kc (cat_free cat) P (by
    intro Γ A i f u v
    apply D.exR
    have b := RV.view (V.last A)
    exact (dGives (RV.const x) b u.up).and
      ((vFirst (vSecond ((V.const G).rd (V.degree b)))).eq v.up)) (by
        rintro _ _ _ ⟨y,u,rfl⟩ ⟨z,v,rfl⟩
        rw [gives_unique u v])
  apply cat.1.mono a
  rintro q _ w ⟨e,⟨y,z,rfl,t,l⟩,eq⟩
  obtain ⟨i,k⟩ := codes_cover (l.trans ((degree_eq _ _).mp t).2)
  exact w ⟨i,y,k,eq⟩
end IU882
