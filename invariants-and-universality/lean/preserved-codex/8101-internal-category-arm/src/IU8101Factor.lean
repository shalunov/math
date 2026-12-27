import IU8101ErgodicJoin

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000


def factor (M : Model.{u}) (Y d : M.obj) : Chart M where
  X := Pt M Y
  addr := Subtype.val
  box := Y
  bound := Subtype.property
  near := fun x y n => Close M d n x.val y.val

def Nowhere (M : Model.{u}) (Y d U : M.obj) :=
  ∀ x, M.mem x Y → ∀ n : N M, ∃ y, M.mem y Y ∧ ∃ k : N M,
    ∀ z, M.mem z Y → Close M d k y z → Close M d n x z ∧ ¬ M.mem z U

def FactorSmall (M : Model.{u}) (Y d : M.obj) (P : M.obj → Prop) :=
  ∃ G, On M M.omega G ∧ (∀ i : N M, Nowhere M Y d (read M G i.v)) ∧
    ∀ x, M.mem x Y → P x → ∃ i : N M, M.mem x (read M G i.v)

def FactorErgodic (M : Model.{u}) (Y d E : M.obj) :=
  ∀ U, M.sub U Y → (factor M Y d).Borel ((factor M Y d).test U) →
    (∀ x y, M.mem x Y → M.mem y Y → M.atPair E x y → (M.mem x U ↔ M.mem y U)) →
    FactorSmall M Y d (fun x => M.mem x U) ∨ FactorSmall M Y d (fun x => ¬ M.mem x U)

namespace ProductSpace
variable {B : ProductSpace M} {x y U E : M.obj} {i : N M}

def single (B : ProductSpace M) (x : M.obj) := tab M B.I fun _ => x

theorem singleV (B : ProductSpace M) {x : Γ → M.obj} (v : V A x) :
    V A (fun t => B.single (x t)) := by
  unfold single tab
  apply V.pick (V.const _)
  fo

theorem single_read (B : ProductSpace M) (x j : M.obj) (h : M.mem j B.I) :
    read M (B.single x) j = x := (tab_spec B.I (V.const x)).2 j h

def Only (B : ProductSpace M) (i : N M) := ∀ j, M.mem j B.I ↔ j = i.v

namespace Only
variable (u : B.Only i)
include u

theorem at_index : M.mem i.v B.I := (u _).mpr rfl
theorem make (h : M.mem x (read M B.X i.v)) : M.mem (B.single x) B.Y := by
  refine (mem_part _ _ _ _).mpr ⟨(tab_spec B.I (V.const x)).1,fun j hj => ?_⟩
  rw [B.single_read _ j hj,(u _).mp hj]
  exact h

theorem inverse (hx : M.mem x B.Y) : B.single (read M x i.v) = x := by
  apply On.ext ((mem_part _ _ _ _).mp (u.make (coord hx u.at_index))).1
    ((mem_part _ _ _ _).mp hx).1
  intro j hj
  rw [B.single_read _ j hj,(u j).mp hj]

theorem near {n : N M} (v : Close M (read M B.Dm i.v) n (read M x i.v) (read M y i.v)) :
    B.Near n x y := by
  intro j hj _
  rw [(u _).mp hj]
  exact v

theorem from_factor (h : (product M B.X B.Dm B.I).Borel ((product M B.X B.Dm B.I).test U)) :
    (factor M (read M B.X i.v) (read M B.Dm i.v)).Borel (fun z => M.mem (B.single z.val) U) := by
  let f : Chart.Continuous (factor M (read M B.X i.v) (read M B.Dm i.v))
      (product M B.X B.Dm B.I) :=
    ⟨fun z => ⟨_,u.make z.property⟩,B.single,fun v => B.singleV v,fun _ => rfl,by
      intro z n
      refine ⟨n,fun y v j hj => ?_⟩
      change Close M _ _ (read M (B.single z.val) j.v) (read M (B.single y.val) j.v)
      rw [B.single_read _ _ hj,B.single_read _ _ hj,(u _).mp hj]
      exact v⟩
  exact f.preimage h

theorem thin (p : B.Valid) (t : Nowhere M (read M B.X i.v) (read M B.Dm i.v) U) :
    B.Thin (fun z => M.mem (read M z i.v) U) := by
  intro a
  obtain ⟨_,q⟩ := p.2
  obtain ⟨n,g⟩ := p.ball_open a _ (p.point a) (p.basic a)
  obtain ⟨y,hy,k,l⟩ := t _ (coord (p.point a) u.at_index) n
  let m := plus (S i) k
  obtain ⟨b,_,w⟩ := (p.near_open (u.make hy) m).basis p (u.make hy) (p.diag (u.make hy) m)
  have z (x) (hx : M.mem x B.Y) (v : B.Ball b x) :
      B.Ball a x ∧ ¬ M.mem (read M x i.v) U := by
    have h := w x hx v i u.at_index (Sle.mp (leP _ _))
    rw [B.single_read _ _ u.at_index] at h
    have e := l _ (coord hx u.at_index) ((q.atCoord i).dist.antitone hy
      (coord hx u.at_index) (leQ _ _) h)
    exact ⟨g x hx (u.near e.1),e.2⟩
  exact ⟨b,fun x hx v => (z x hx v).1,fun x hx v => (z x hx v).2⟩

theorem small (p : B.Valid) (ad : AD M) {P : M.obj → Prop}
    (h : FactorSmall M (read M B.X i.v) (read M B.Dm i.v) P) :
    B.Small (fun z => P (read M z i.v)) := by
  obtain ⟨G,_,k,e⟩ := h
  have d : IU8111DC.FamilyD (M:=M) (fun j z => M.mem (read M z i.v) (read M G j.v)) :=
    fun n v => (v.rd (V.const _)).mem ((V.const _).rd n.v)
  exact (small_countable ad d (fun j => (u.thin p (k j)).small (fun v => d (Num.const _) v))).mono
    (fun _ hz v => e _ (coord hz u.at_index) v)

theorem ergodic (p : B.Valid) (ad : AD M) (f : Family M B.X E)
    (t : FactorErgodic M (read M B.X i.v) (read M B.Dm i.v) (read M E i.v)) :
    B.Ergodic E := by
  intro U b v
  let C := factor M (read M B.X i.v) (read M B.Dm i.v)
  let P := fun x => M.mem (B.single x) U
  have g := test_of_borel (C:=C) (P:=P) ((B.singleV (V.root M)).mem (V.const U)) (u.from_factor b)
  let W := cut C P
  have w (x) (hx : M.mem x (read M B.X i.v)) : M.mem x W ↔ P x := cut_iff C g.1 ⟨x,hx⟩
  have k := t W (cut_sub _ g.1) (fun S σ => ⟨_,g.2 S σ,fun _ => Iff.rfl⟩)
  have l (x) (hx : M.mem x B.Y) : M.mem (read M x i.v) W ↔ M.mem x U := by
    rw [w _ (coord hx u.at_index)]
    unfold P
    rw [u.inverse hx]
  have e (x y) (hx : M.mem x (read M B.X i.v)) (hy : M.mem y (read M B.X i.v))
      (h : M.atPair (read M E i.v) x y) : M.mem x W ↔ M.mem y W := by
    rw [w _ hx,w _ hy]
    apply v _ _ (u.make hx) (u.make hy)
    apply (q_eq f p.1 (u.make hx) (u.make hy)).mpr
    intro j hj
    rw [B.single_read _ _ hj,B.single_read _ _ hj,(u _).mp hj]
    exact h
  exact (k e).imp (fun h => (Small.congr l).mp (u.small p ad h))
    (fun h => (Small.congr (fun x hx => not_congr (l x hx))).mp (u.small p ad h))
end Only
end ProductSpace
end IU8101.FO
