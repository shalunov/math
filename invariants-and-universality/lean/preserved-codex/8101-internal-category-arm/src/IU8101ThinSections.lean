import IU8101Classifier

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

namespace ProductSpace
variable {B : ProductSpace M} {x y z : M.obj} {a b c n m : N M} {P Q : M.obj → Prop}
variable {I J U H K x' y' : M.obj}

def Bad (B : ProductSpace M) (I J U : M.obj) (a : N M) (x : M.obj) :=
  ¬ ∃ b, (B.block J).Ref b a ∧ ∀ y, M.mem y (B.block J).Y →
    (B.block J).Ball b y → ¬ B.Sec I U x y

theorem badD (B : ProductSpace M) (I J : M.obj) {U x : Γ → M.obj} {a : Γ → N M}
    (v : V A U) (j : Num A a) (u : V A x) : D A (fun z => B.Bad I J (U z) (a z) (x z)) := by
  unfold Bad
  repeat' first | with_reducible apply refD | with_reducible apply ballD
                | with_reducible apply secD | fo2

theorem Thin.small (t : B.Thin P) (d : Definable (M:=M) P) : B.Small P := by
  let E := fun b => ∀ x, M.mem x B.Y → B.Ball b x → ¬ P x
  have e : D (base M) (fun z => E (hi (asN M z))) := by
    apply D.all
    let v := V.last (base M)
    exact (v.mem (V.const _)).imp ((B.ballD (Num.norm (V.root M)).hi.up v).imp (d v).neg)
  obtain ⟨r,g⟩ := sep M.omega e
  have w (i b : N M) : M.mem (cp i b).v r ↔ E b := by
    rw [g,and_iff_right (cp _ _).ok,asN_v,hi_cp]
  refine ⟨r,fun _ h => ((g _).mp h).1,fun i a => ?_,fun x hx h c => ?_⟩
  · obtain ⟨b,k,u⟩ := t a
    exact ⟨b,(w _ _).mpr u,k⟩
  obtain ⟨b,k,u⟩ := c 0
  exact (w _ _).mp k _ hx u h

namespace Divides
variable (s : B.Divides I J)
include s

theorem subrectangle (a b : N M) :
    ∃ c : N M, ∀ z, M.mem z B.Y → B.Ball c z →
      (B.block I).Ball a (rest M I z) ∧ (B.block J).Ball b (rest M J z) := by
  have o := (s.preimage (s.first.ball_open a)).inter
    (s.symm.preimage (s.second.ball_open b)) s.valid
  have hx := s.first.point a
  have hy := s.second.point b
  obtain ⟨c,_,l⟩ := o.basis s.valid (s.pair hx hy)
    ⟨(s.recover hx hy).1.symm ▸ s.first.basic a,(s.recover hx hy).2.symm ▸ s.second.basic b⟩
  exact ⟨c,l⟩

theorem thin_bad (t : B.Thin (fun z => M.mem z U)) (a : N M) :
    (B.block I).Thin (B.Bad I J U a) := by
  intro c
  obtain ⟨k,l⟩ := s.subrectangle c a
  obtain ⟨j,v,g⟩ := t k
  obtain ⟨m,n,_,_,w⟩ := s.rectangle (s.valid.ball_open j) (s.valid.point j) (s.valid.basic j)
  have u (x y) (hx : M.mem x (B.block I).Y) (hy : M.mem y (B.block J).Y)
      (h : (B.block I).Ball m x) (b : (B.block J).Ball n y) :
      (B.block I).Ball c x ∧ (B.block J).Ball a y := by
    have e := l _ (s.pair hx hy) (v _ (s.pair hx hy) (w x y hx hy h b))
    rwa [(s.recover hx hy).1,(s.recover hx hy).2] at e
  refine ⟨m,fun x hx h => (u _ _ hx (s.second.point n) h (s.second.basic n)).1,
    fun x hx h e => e ⟨n,fun y hy b => (u _ _ hx hy h b).2,fun y hy b => ?_⟩⟩
  exact g _ (s.pair hx hy) (w x y hx hy h b)

theorem small_sections (ad : AD M) (t : B.Small P) :
    (B.block I).Small (fun x => ¬ (B.block J).Small (fun y => P (B.merge I x y))) := by
  obtain ⟨G,_,l,g⟩ := (small_cover s.valid).mp t
  let F := fun i => B.Bad I J (read M G (lo i).v) (hi i)
  have d : IU8111DC.FamilyD F := fun n u =>
    B.badD I J ((V.const G).rd n.lo.v) n.hi u
  have h (i) : (B.block I).Small (F i) := (s.thin_bad (l (lo i)).2.2 (hi i)).small
    (fun u => d (Num.const _) u)
  apply (small_countable ad d h).mono
  intro x hx v
  apply byContradiction
  intro k
  apply v
  let T := fun (i b : N M) => ∀ y, M.mem y (B.block J).Y →
    (B.block J).Ball b y → ¬ B.Sec I (read M G i.v) x y
  have w : D (base M) (fun z => T (lo (asN M z)) (hi (asN M z))) := by
    unfold T
    repeat' first | with_reducible apply ballD | with_reducible apply secD | fo2
  obtain ⟨r,u⟩ := sep M.omega w
  have e (i b : N M) : M.mem (cp i b).v r ↔ T i b := by
    rw [u,and_iff_right (cp _ _).ok,asN_v,lo_cp,hi_cp]
  refine ⟨r,fun _ z => ((u _).mp z).1,fun i a => ?_,fun y hy z c => ?_⟩
  · have q : ¬ B.Bad I J (read M G i.v) a x := by
      intro z
      apply k
      refine ⟨cp i a,?_⟩
      unfold F
      rwa [lo_cp,hi_cp]
    obtain ⟨b,f,m⟩ := not_not.mp q
    exact ⟨b,(e _ _).mpr m,f⟩
  obtain ⟨i,m⟩ := g _ (s.pair hx hy) z
  obtain ⟨b,f,o⟩ := c i
  exact (e _ _).mp f _ hy o m

end Divides
end ProductSpace
end IU8101.FO
