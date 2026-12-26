import IU882Predict
open IU16410 IU823FO Classical
noncomputable section
namespace IU882
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

open Predict

/-- The first player chooses a bit index. The second predicts the bit
before the rest of the degree is played. Any first-player strategy
loses on its own degree, by selecting the correct first response. -/
theorem predict_bits (ad : AD M) (G : M.obj) :
    ∃ b : Real M, ∀ x, TLe b x → ∀ i : N M,
      M.mem i.v (read M G (degree x)) ↔ M.mem i.v (read M G (degree b)) := by
  obtain ⟨W,hW,e⟩ := game G
  rcases ad W hW with ⟨s,hs,win⟩|⟨s,hs,win⟩
  · let b := code s
    let A := M.mem (s (cp 0 0)).v (read M G (degree b))
    let v : N M := if A then 0 else 1
    obtain ⟨p,q,h,k,u,l,t,d⟩ := Predict.first (codeRead hs (TLe.refl b)) v
    have r := (e p q h k).mp ((win p q h k (by simpa only [ite_true] using u)).mpr trivial)
    unfold Miss at r
    rw [t,l,d] at r
    change ¬ (v = 0 ↔ A) at r
    exact (r (by by_cases a : A <;> simp [v,a,nz])).elim
  · let b := code s
    have force (x : Real M) (h : TLe b x) (i : N M) :
        s (cp (cp 0 0) i) = 0 ↔ M.mem i.v (read M G (degree x)) := by
      obtain ⟨p,q,hp,hq,u,l,t,d⟩ := Predict.second (codeRead hs h) i
      have r : ¬ Miss G p q := fun z =>
        (win p q hp hq (by simpa only [ite_false] using u)).mp ((e p q hp hq).mpr z)
      unfold Miss at r
      rw [l,t,d] at r
      exact not_not.mp r
    exact ⟨b,fun x hx i => (force x hx i).symm.trans (force b (TLe.refl b) i)⟩

theorem cone_constant (ad : AD M) {G} (g : Maps M (Deg M) (C M) G) :
    ∃ b : Real M, ∀ x, TLe b x → read M G (degree x) = read M G (degree b) := by
  obtain ⟨b,h⟩ := predict_bits ad G
  refine ⟨b,fun x l => ?_⟩
  obtain ⟨r,e⟩ := (C_spec _).mp (g.2 _ ((deg_spec _).mpr ⟨x,rfl⟩))
  obtain ⟨s,f⟩ := (C_spec _).mp (g.2 _ ((deg_spec _).mpr ⟨b,rfl⟩))
  rw [e,f]
  exact congrArg Real.v (Real.by_mem fun i => by rw [← e,← f]; exact h x l i)

theorem no_degree_injection (ad : AD M) {G} (g : Maps M (Deg M) (C M) G) :
    ¬ inj M (Deg M) G := by
  intro j
  obtain ⟨b,t⟩ := cone_constant ad g
  obtain ⟨y,h⟩ := escape b
  have d := j _ _ ((deg_spec _).mpr ⟨join b y,rfl⟩) ((deg_spec _).mpr ⟨b,rfl⟩)
    (t _ (join_l b y))
  exact h ((join_r b y).trans ((degree_eq _ _).mp d).1)

/-- In fact no internal complete real invariant exists, even with no
Borel restriction. The quotient graph is formed in the given model. -/
theorem nonsmooth (ad : AD M) {g} (m : Maps M (C M) (C M) g) :
    ¬ ∀ x y : Real M, degree x = degree y ↔ read M g x.v = read M g y.v := by
  intro r
  let P := fun d z => ∃ x : Real M, d = degree x ∧ z = read M g x.v
  let F := fun d => pick M.empty (P d)
  have v : V (base M) F := by
    apply V.pick (r:=P) (V.const _)
    unfold P; iq
  have e (x : Real M) : F (degree x) = read M g x.v := by
    apply pick_spec (p:=P (degree x)) ⟨x,rfl,rfl⟩
    rintro _ ⟨y,k,rfl⟩
    exact (r _ _).mp k.symm
  obtain ⟨G,hG,t⟩ := realize (Deg M) (C M) F v (by
    intro d hd
    obtain ⟨x,rfl⟩ := (deg_spec _).mp hd
    rw [e]
    exact m.2 _ ((C_spec _).mpr ⟨_,rfl⟩))
  apply no_degree_injection ad hG
  intro a b ha hb s
  rw [t _ ha,t _ hb] at s
  obtain ⟨x,rfl⟩ := (deg_spec _).mp ha
  obtain ⟨y,rfl⟩ := (deg_spec _).mp hb
  rw [e,e] at s
  exact (r _ _).mpr s
end IU882
