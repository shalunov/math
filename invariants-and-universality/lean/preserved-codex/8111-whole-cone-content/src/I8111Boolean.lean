import I8111Open

/-! Exact complementation and intersection in the class of events made open by fixing covers over arbitrary projections. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T D A₀ : Tree M} {r : Prop} {K : M.obj} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


def back (D : Tree M) (G P : M.obj) :=
  Chart.part M (paths D) (fun p => M.mem (project M G p) P)

theorem back_iff (D : Tree M) (G P p : M.obj) :
    M.mem p (back D G P) ↔ Path D p ∧ M.mem (project M G p) P := by
  rw [back,Chart.part_spec ((projectD G (V.root M)).mem (V.const _)),paths_iff]

theorem Good.neg (a : Good T P) (ac : Brief824.Relative.choice M.toSets) (e : ∀ p, Path T p →
    (M.mem p Q ↔ ¬M.mem p P)) : Good T Q := by
  intro D G j n
  obtain ⟨R,d,v,w⟩ := a D G j n
  let H := preimage d (back D G P)
  have m (p) (u : Path R p) : M.mem p H ↔ M.mem (project M G (project M d.node p)) P := by
    unfold H
    rw [preimage_iff,back_iff,and_iff_right u,and_iff_right (d.projection.path u)]
  have c : ClosedPayoff R (complement R H) := by
    refine ⟨fun _ h => (paths_iff _ _).mpr ((complement_iff _ _ _).mp h).1,?_⟩
    intro p r
    change ¬M.mem p.val (complement R H) at r
    rw [complement_iff,and_iff_right p.2,not_not,m _ p.2] at r
    obtain ⟨l,u⟩ := w _ p.2 r
    refine ⟨l,fun q t => ?_⟩
    change ¬M.mem q.val (complement R H)
    rw [complement_iff,and_iff_right q.2,not_not,m _ q.2]
    exact u _ q.2 t
  obtain ⟨b,z⟩ := closed_payoff_cover ac c n
  refine ⟨_,b.comp d,(z.fixed.anchor.mono (leP n n)).comp v,?_⟩
  apply ((open_iff _ _).mp z.clopen.1).congr
  intro p h
  dsimp only [Cover.comp]
  have t := b.projection.path h
  rw [preimage_iff,and_iff_right h,complement_iff,and_iff_right t,m _ t,
      b.projection.comp_path d.projection h,e _ (j.path (d.projection.path t))]

theorem Good.inter (a : Good T P) (b : Good T Q) (e : ∀ p, Path T p →
    (M.mem p H ↔ M.mem p P ∧ M.mem p Q)) : Good T H := by
  intro D G j n
  obtain ⟨R,d,v,w⟩ := a D G j n
  obtain ⟨R',d',v',w'⟩ := b R _ (d.projection.comp j) n
  refine ⟨_,d'.comp d,v'.comp v,?_⟩
  apply ((w.pull d'.projection).inter w').congr
  intro p h
  dsimp only [Cover.comp]
  have t := d'.projection.path h
  rw [d'.projection.comp_path d.projection h,d.projection.comp_path j t,
    e _ (j.path (d.projection.path t))]

end IU8111DC.TreeGame.Challenge
