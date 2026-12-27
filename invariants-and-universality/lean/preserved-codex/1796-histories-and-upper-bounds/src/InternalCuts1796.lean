import PositiveMetric1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

/-- Nonnegative reals of M, as upper cuts on all of its positive fractions.
    The cut of zero is the entire fraction set. -/
structure UpperCut (M : ZFCModel.{0}) (Q x : M.obj) : Prop where
  sub : M.sub x Q
  finite : ∃ q : Radius M, M.mem (frac q) x
  upper : ∀ a b : Radius M, a.le b → M.mem (frac a) x → M.mem (frac b) x
  round : ∀ b : Radius M, M.mem (frac b) x → ∃ a, Strict a b ∧ M.mem (frac a) x

def CutLine (M : ZFCModel.{0}) (Q R : M.obj) :=
  ∀ x, M.mem x R ↔ UpperCut M Q x

variable {Q R x y z : M.obj} {a b c : Radius M}

theorem Strict.right (h : Strict a b) (l : b.le c) : Strict a c :=
  ⟨le_radius h.1 l,fun k => h.2 (le_radius l k)⟩

theorem Strict.left (h : Strict b c) (l : a.le b) : Strict a c :=
  ⟨le_radius l h.1,fun k => h.2 (le_radius k l)⟩

theorem upper_line (q : Fractions M Q) : ∃ R, CutLine M Q R := by
  obtain ⟨L,h⟩ := M.cut (M.power Q) (M.env Q)
    (fun s => (∃ u, M.mem u (s 0)) ∧
      (∀ u v, M.mem u (s 0) → M.mem v (s 1) → Ground.Below M u v → M.mem v (s 0)) ∧
      (∀ v, M.mem v (s 0) → ∃ u, M.mem u (s 0) ∧ Ground.Below M u v ∧ ¬Ground.Below M v u))
    (by repeat first | apply dBelow | apply D.atom | apply D.neg | apply D.imp |
          apply D.every | apply D.both | apply D.some)
  refine ⟨L,fun x => ?_⟩
  rw [h,M.laws.power_spec]
  constructor
  · rintro ⟨s,⟨u,t⟩,b,c⟩
    obtain ⟨a,rfl⟩ := (q _).mp (s _ t)
    refine ⟨s,⟨a,t⟩,fun _ v l e => b _ _ e (q.has v) (below_iff.mpr l),?_⟩
    intro v hv
    obtain ⟨w,f,l,n⟩ := c _ hv
    obtain ⟨r,rfl⟩ := (q _).mp (s _ f)
    exact ⟨r,⟨below_iff.mp l,fun g => n (below_iff.mpr g)⟩,f⟩
  · intro i
    obtain ⟨a,t⟩ := i.finite
    refine ⟨i.sub,⟨_,t⟩,?_,?_⟩
    · intro u v hu hv l
      obtain ⟨d,rfl⟩ := (q _).mp (i.sub _ hu)
      obtain ⟨e,rfl⟩ := (q _).mp hv
      exact i.upper d e (below_iff.mp l) hu
    · intro v hv
      obtain ⟨e,rfl⟩ := (q _).mp (i.sub _ hv)
      obtain ⟨r,s,p⟩ := i.round e hv
      exact ⟨_,p,below_iff.mpr s.1,fun l => s.2 (below_iff.mp l)⟩

theorem line_small (gch : M.GCH) (q : M.AtMost Q M.omega) (r : CutLine M Q R) :
    Below M R :=
  (((omega_below M).mono q).pow gch).mono
    (sub_bound (fun x h => (M.laws.power_spec _ _).mpr ((r x).mp h).sub))

theorem zero_cut (q : Fractions M Q) : UpperCut M Q Q := by
  refine ⟨fun _ h => h,⟨_,q.has (twoRadius M)⟩,fun _ b _ _ => q.has b,?_⟩
  intro b _
  obtain ⟨r,l⟩ := smaller_radius b
  exact ⟨r,l,q.has r⟩

theorem cut_order (q : Fractions M Q) (u : UpperCut M Q x) (v : UpperCut M Q y) :
    M.sub y x ∨ M.sub x y := by
  by_cases l : M.sub y x
  · exact .inl l
  right
  intro b hb
  obtain ⟨a,rfl⟩ := (q _).mp (u.sub _ hb)
  apply Classical.byContradiction
  intro n
  apply l
  intro d hd
  obtain ⟨e,rfl⟩ := (q _).mp (v.sub _ hd)
  exact u.upper a e ((radius_le_total _ _).resolve_right (fun p => n (v.upper _ _ p hd))) hb

end IU1796.History
