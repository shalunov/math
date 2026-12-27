import IU881Reader
/-! A finite stage covers the selected compact set for any particular
bit. All searches and compactness bounds are in the model. -/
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

open IU821FO Computes
variable {p c y : Real M} {o G L B F' f' g' h' : Fn M}

variable {U : Real M}

theorem finite_cover (h : ∀ x, OpenAt U 0 x) : ∃ n, ∀ x, stage U 0 n x := by
  apply Classical.byContradiction; intro no
  let O := numeric U 0
  have t (n : N M) : ∃ w, Shift.front M.empty O M.empty n w := by
    obtain ⟨x,e⟩ := Classical.not_forall.mp (show ¬ ∀ x, stage U 0 n x from fun b => no ⟨n,b⟩)
    have s := (pre_ext n x.v).1
    refine ⟨pre n x.v,s,fun _ _ _ _ b => (M.empty_spec _ b).elim,fun a => ?_⟩
    obtain ⟨y,r,u⟩ := to_hit (B:=U) a
    have w : Agree (view M (pre n x.v)) x n := as_agree (by rw [as_view s]; exact pre_same _ _)
    change Cyl (view M (pre n x.v)) n = Cyl y n at r
    rw [cyl_eq w] at r
    have v : InCyl x (Cyl y n) := by rw [← r]; exact own _ _
    exact e (stageL _ _ _ _ _ (agreeCyl v) u)
  let x : Real M := ⟨path M M.empty O M.empty,fun _ h => ((path_mem _ _ _ _ _).mp h).1⟩
  obtain ⟨n,d⟩ := from_open (h x)
  obtain ⟨l,u,w,g,s⟩ := path_live t n n
  exact g.2.2 ⟨g.1,n,u,s.rev.carry d⟩

def voted (G : Fn M) (i b n : N M) (x : Real M) :=
  ∃ j, j ≤ n ∧ sample G x i j = S b

theorem votedR (d : Inside G) (i b n : N M) : Region M (voted G i b n) := by
  intro Γ A x u
  apply D.exN
  have j := Num.norm (V.last A)
  exact (j.le (Num.const _)).and
    (((FnV.fixed d).call ((Num.const i).cp (cylD u.up j))).eq (Num.const _))

theorem votedL (G : Fn M) (i b n : N M) : Local n (voted G i b n) := by
  rintro x y e ⟨j,d,h⟩
  exact ⟨j,d,by unfold sample at *; rwa [← cyl_eq (e.mono d)]⟩

theorem complete_at (d : Inside G) (h : soundPiece U G c) (i m : N M) :
    ∃ n, m ≤ n ∧ ∀ x, stage U 0 n x ∨ voted G i (bit c i) n x := by
  let p := fun (_ : N M) w => ∀ x : Real M, InCyl x w →
    stage U 0 (lo w) x ∨ sample G x i (lo w) = S (bit c i)
  have k := (Num.norm (V.root M)).hi
  have z := RV.view (V.last (base M))
  obtain ⟨B,v⟩ := mark_set p (by
    apply IU881.allR
    exact (inCylD z k.up).imp ((stageD (RV.const _) (Num.const _) k.lo.up z).or
      (((FnV.fixed d).call ((Num.const i).cp (cylD z k.lo.up))).eq (Num.const _))))
  have a (x) : OpenAt B 0 x := by
    by_cases e : OpenAt U 0 x
    · obtain ⟨n,t⟩ := (covered _ _ _).mp e
      refine ⟨_,(v _ _).mpr (fun y u => .inl ?_),own x n⟩
      rw [Cyl,lo_tab]; exact stageL _ _ _ _ _ (agreeCyl u) t
    obtain ⟨n,t⟩ := (h x e i).2
    specialize t n (refl _)
    refine ⟨_,(v _ _).mpr (fun y u => .inr ?_),own x n⟩
    unfold sample at *
    rw [show lo (Cyl x n) = n from lo_tab _ _,← cyl_eq (agreeCyl u)]; exact t
  obtain ⟨n,b⟩ := finite_cover a
  refine ⟨plus m n,leP _ _,fun x => ?_⟩
  obtain ⟨w,l,r,u⟩ := b x
  have e := ll l (leQ m n)
  exact ((v _ _).mp r x u).imp (stage_mono e x) (fun t => ⟨_,e,t⟩)

end IU881.Freeze
