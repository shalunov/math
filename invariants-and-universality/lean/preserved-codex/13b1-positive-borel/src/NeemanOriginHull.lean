import NeemanRegularImage
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5200000
open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {X Y P Q B H θ π : M.obj}

structure Stage (M : ZFCModel.{0}) (X : M.obj) : Prop extends Local M X where
  countable : SourceClosed M X

theorem initial (cf : M.Cofinality θ θ) (w : M.mem M.omega θ)
    (h : levels M θ H) : Stage M (M.app H θ) := by
  have u := (h.2 _ (at_top _ _) _).mpr ⟨_,w,h.ordinals cf.1.1 (below_top w)⟩
  exact ⟨rank_local cf.1.1 (regular_limit cf w) h u,initial_source cf w h⟩

/-- An actual anticollapse fixes a transitive part of its range. -/
theorem anticollapse (e : Elementary M Q P π) (tq : M.isTrans Q) (b : M.isTrans B)
    (covers : ∀ x, M.mem x B → ∃ z, M.mem z Q ∧ M.app π z = x) :
    M.sub B Q ∧ ∀ x, M.mem x B → M.app π x = x := by
  have fix (x) (xb : M.mem x B) (z) (zq : M.mem z Q) (p : M.app π z = x) : z = x := by
    by_contra bad
    obtain ⟨D,d⟩ := M.cut B (push Q (M.env π))
      (fun s => ∃ z, M.mem z (s 1) ∧ M.atPair (s 2) z (s 0) ∧ z ≠ s 0) (by sets16410)
    change ∀ a, M.mem a D ↔ M.mem a B ∧ ∃ y, M.mem y Q ∧ M.atPair π y a ∧ y ≠ a at d
    have k := (d x).mpr ⟨xb,z,zq,p ▸ (e.1.2 _ zq).2,bad⟩
    obtain ⟨a,ad,l⟩ := M.laws.foundation _ (nonempty_set k)
    obtain ⟨ab,y,yq,ya,n⟩ := (d _).mp ad
    have lift i (ia : M.mem i a) j (jq : M.mem j Q) (u : M.app π j = i) : j = i := by
      by_contra no
      exact l i ia ((d _).mpr ⟨b _ ab _ ia,j,jq,u ▸ (e.1.2 _ jq).2,no⟩)
    apply n
    apply M.laws.ext
    intro i
    constructor
    · intro iy
      have iq := tq _ yq _ iy
      have h := (e.mem_iff iq yq).mpr iy
      rw [map_at e.1 ya] at h
      exact (lift _ h _ iq rfl).symm ▸ h
    intro ia
    obtain ⟨j,jq,u⟩ := covers _ (b _ ab _ ia)
    have ji := lift _ ia j jq u
    subst j
    exact (e.mem_iff jq yq).mp (by rw [map_at e.1 ya,u];exact ia)
  have both (x) (xb : M.mem x B) : M.mem x Q ∧ M.app π x = x := by
    obtain ⟨z,zq,u⟩ := covers x xb
    obtain rfl := fix x xb z zq u
    exact ⟨zq,u⟩
  exact ⟨fun _ xb => (both _ xb).1,fun _ xb => (both _ xb).2⟩

theorem hull_stage (e : Elementary M Q P π) (tq : M.isTrans Q) (l : Local M P)
    (b : M.isTrans B) (w : M.mem M.omega B) (c : SourceClosed M B)
    (covers : ∀ x, M.mem x B → ∃ z, M.mem z Q ∧ M.app π z = x) :
    Stage M Q ∧ ∀ x, M.mem x B → M.app π x = x := by
  obtain ⟨s,t⟩ := anticollapse e tq b covers
  exact ⟨⟨l.down e tq (s _ w),source_mono c s⟩,t⟩

/-- The finite fragment on the copied carrier follows via the original
two rank-cut arrows. Both arrows use the same predecessor source. -/
theorem through_predecessor {Z N π₀ i j : M.obj} (q : Local M Q)
    (πk : Elementary M Z Q π₀) (tz : M.isTrans Z) (wz : M.mem M.omega Z)
    (ultra : Elementary M Z N i) (tn : M.isTrans N)
    (copy : Elementary M N P j) (tp : M.isTrans P) :
    Local M N ∧ Local M P := by
  have l := (q.down πk tz wz).up ultra tn
  exact ⟨l,l.up copy tp⟩

end IU13B1.Neeman
