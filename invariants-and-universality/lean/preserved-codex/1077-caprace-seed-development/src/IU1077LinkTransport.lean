import IU1077LinkIncidence
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
namespace Incidence
variable {G : Type} [Group G] (f : E →* G)

theorem hub_exists {v x h d} (hc : Corner f v x h d) : ∃ g, h = hub f v g := by
  cases v with
  | a => obtain ⟨t,_,he,_⟩ := hc; exact ⟨t.1,he⟩
  | b => obtain ⟨t,_,he,_⟩ := hc; exact ⟨t.1,he⟩
  | c i =>
    change Triangle G at h
    exact ⟨h.1,Prod.ext rfl hc.1⟩

/-- An alternating non-backtracking walk defined by actual corners. -/
inductive Around (v : V) (x : Node f) : Hub f v → Dart f → ℕ → Hub f v → Prop
  | last {u w d} : Corner f v x u d → Corner f v x w d → u ≠ w → Around v x u d 1 w
  | next {u w z d e n} : Corner f v x u d → Corner f v x w d → u ≠ w → d ≠ e →
      Around v x w e n z → Around v x u d (n+1) z

theorem corner_step {v x h k d} (hu : Corner f v x h d) (hw : Corner f v x k d)
    (hn : h ≠ k) (g : G) (hg : h = hub f v g) :
    ∃ (i : Index v) (a : E), a ∈ panel v i ∧ a ≠ 1 ∧ k = hub f v (g*f a) ∧
      d = spoke f v i g ∧ d = spoke f v i (g*f a) := by
  obtain ⟨r,rfl⟩ := hub_exists f hw
  subst h
  obtain ⟨_,i,hi⟩ := (corners_at f v x g d).mp hu
  obtain ⟨_,j,hj⟩ := (corners_at f v x r d).mp hw
  have he := spoke_tag f (hi.symm.trans hj)
  subst j
  obtain ⟨a,ha,hf⟩ := (spoke_eq f).mp (hi.symm.trans hj)
  have hr : g*f a = r := by rw [hf,mul_inv_cancel_left]
  refine ⟨i,a,ha,?_,by rw [hr],hi,by rw [hr]; exact hj⟩
  intro e
  exact hn (congrArg (hub f v) (by simpa [e] using hr))

theorem around_segment {v x h k d n} (hw : Around f v x h d n k)
    (g : G) (hg : h = hub f v g) :
    ∃ (i : Index v) (a : E), a ∈ v.K ∧ Segment (panel v) i n a ∧
      k = hub f v (g*f a) ∧ d = spoke f v i g := by
  induction hw generalizing g with
  | last h k hn =>
    obtain ⟨i,a,ha,hne,hk,hd,_⟩ := corner_step f h k hn g hg
    exact ⟨i,a,panel_le v i ha,.single ha hne,hk,hd⟩
  | next h k hn hd _ ih =>
    obtain ⟨i,a,ha,hne,hk,h₁,h₂⟩ := corner_step f h k hn g hg
    obtain ⟨j,b,hb,hs,hz,he⟩ := ih _ hk
    have hij : i ≠ j := fun e => hd (h₂.trans (by rw [e,he]))
    exact ⟨i,a*b,v.K.mul_mem (panel_le v i ha) hb,.cons ha hne hij hs,
      by rw [map_mul,← mul_assoc]; exact hz,h₁⟩

def faithful : Prop := ∀ v : V, ∀ g ∈ v.K, f g = 1 → g = 1

theorem upstairs_faithful : faithful up := fun _ _ _ h => h
theorem quotient_faithful : faithful ρ := fun v _ hg he =>
  local_injective hg (v.K.one_mem) (he.trans (map_one ρ).symm)

theorem spoke_step (hf : faithful f) {v : V} {i : Index v} {a : E}
    (ha : a ∈ panel v i) (hn : a ≠ 1) (g : G) :
    Corner f v (node f v g) (hub f v g) (spoke f v i g) ∧
    Corner f v (node f v g) (hub f v (g*f a)) (spoke f v i g) ∧
    hub f v g ≠ hub f v (g*f a) := by
  have e := rechart f v g ⟨a,panel_le v i ha⟩
  refine ⟨(corners_at f _ _ _ _).mpr ⟨rfl,i,rfl⟩,
    (corners_at f _ _ _ _).mpr ⟨e,i,(reedge f (outer v i) (outward v) g ⟨a,ha⟩).symm⟩,?_⟩
  intro he
  exact hn (hf v a (panel_le v i ha)
    (mul_left_cancel ((hub_injective f v he).symm.trans (mul_one _).symm)))

theorem segment_around (hf : faithful f) {v : V} {i n a}
    (h : Segment (panel v) i n a) (g : G) :
    Around f v (node f v g) (hub f v g) (spoke f v i g) n (hub f v (g*f a)) := by
  induction h generalizing g with
  | single ha hn =>
    obtain ⟨h,k,he⟩ := spoke_step f hf ha hn g
    exact .last h k he
  | @cons i j a b n ha hn hij _ ih =>
    obtain ⟨h,k,he⟩ := spoke_step f hf ha hn g
    have hc := ih (g*f a)
    rw [show node f v (g*f a) = node f v g from rechart f v g ⟨a,panel_le v i ha⟩] at hc
    rw [map_mul,← mul_assoc]
    exact .next h k he (fun e => hij (spoke_tag f e)) hc

end Incidence

end
end IU1077.Cap.Development
