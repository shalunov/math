import IU8101Unbounded

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

namespace Category
variable {X Dm C R E W O U L x y z t : M.obj} {h n m : N M}
open ProductSpace

variable {G I : M.obj}

theorem splitting (p : Codes M X Dm C R) (a : M.sub I M.omega) :
    ∃ J, (full M X Dm C).Divides I J := by
  obtain ⟨J,e⟩ := sep M.omega ((V.root M).mem (V.const I)).neg
  exact ⟨J,full_split p ⟨a,e⟩⟩

def AllSides (M : Model.{u}) (X Dm C E G t : M.obj) :=
  ∀ i : N M, Selected M X Dm C E G i →
    ∃ z, M.mem z (Part M X (one i)) ∧
      q M X E (one i) z = rest M (one i) t ∧ M.mem z (read M G i.v)

theorem allSidesD (X Dm C E G : M.obj) {t : Γ → M.obj} (v : V A t) :
    D A (fun a => AllSides M X Dm C E G (t a)) := by
  unfold AllSides
  apply D.allN
  let i := Num.norm (V.last A)
  apply D.imp (selectedD _ _ _ _ _ i)
  apply D.ex
  let a := oneV i.up
  exact ((V.last _).mem (partV X a)).and
    (((qV (V.const X) (V.const E) a (V.last _)).eq (restV a v.up.up)).and
      ((V.last _).mem ((V.const G).rd i.up.v)))

theorem allSides_iff (Dm C E G : M.obj) (hx : M.mem x (Part M X M.omega)) :
    AllSides M X Dm C E G (q M X E M.omega x) ↔
      ∀ i : N M, Selected M X Dm C E G i → M.mem (rest M (one i) x) (read M G i.v) := by
  constructor
  · intro h i v
    obtain ⟨z,u,t,w⟩ := h i v
    rw [← q_rest (one_omega i)] at t
    exact (v.2.1 _ _ u (rest_mem (one_omega i) hx) t).mp w
  exact fun l i v => ⟨_,rest_mem (one_omega i) hx,q_rest (one_omega i) _ _ _,l i v⟩

theorem fresh (ad : AD M) (p : Codes M X Dm C R)
    (u : ∀ h : N M, ∃ i, h ≤ i ∧ Selected M X Dm C E G i) :
    (full M X Dm C).Small (Lift M X E (AllSides M X Dm C E G)) := by
  let B := full M X Dm C
  apply small_of_local (B:=B) (P:=Lift M X E (AllSides M X Dm C E G)) ad (fun v => allSidesD _ _ _ _ _ (qV (V.const _) (V.const _) (V.const _) v))
  intro a
  obtain ⟨i,hi,t⟩ := u (S (lo a))
  obtain ⟨b,l⟩ := (t.sides ad p).2
  obtain ⟨J,s⟩ := splitting p (one_omega i)
  have o := (s.valid.ball_open a).inter (s.preimage (s.first.ball_open b)) s.valid
  have h := s.first.point b
  have k := rest_mem s.other (s.valid.point a)
  let y := B.merge (one i) ((B.block (one i)).center b) (rest M J (B.center a))
  have hy : M.mem y B.Y := s.pair h k
  have r : B.Ball a y := by
    intro j hj v
    have f : ¬ M.mem j.v (one i) := by
      intro g
      have e : j = i := by
        have w := congrArg (asN M) ((one_iff i _).mp g)
        rwa [asN_v,asN_v] at w
      exact nlt hi (e ▸ v)
    unfold y
    rw [s.merge_spec _ _ _ hj,ite_eq_right f,(rest_spec M J _).2 _ ((s.right _).mpr ⟨hj,f⟩)]
    exact s.valid.basic a j hj v
  have g : (B.block (one i)).Ball b (rest M (one i) y) := by
    unfold y
    rw [(s.recover h k).1]
    exact s.first.basic b
  obtain ⟨c,_,e⟩ := o.basis s.valid hy ⟨r,g⟩
  refine ⟨c,fun x hx v => (e x hx v).1,?_⟩
  apply (projection s ad l).mono
  exact fun x hx f => ⟨(e _ hx f.1).2,not_not.mpr ((allSides_iff _ _ _ _ hx).mp f.2 i t)⟩
end Category
end IU8101.FO
