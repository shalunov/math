import IU632Sum
import IU632Lex

/-! Fullness and the disjoint sum of two internal bijections. -/
namespace InvariantsUniversality.Chapter6.InternalJ
open IU16410 IU823FO
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 800000

theorem full_image {S T : M.obj} {f : M.obj → M.obj} (vf : V (base M) f)
    (hf : ∀ x, M.mem x S → M.mem (f x) T)
    (hi : ∀ x y, M.mem x S → M.mem y S → f x = f y → x = y) (hs : sub M.mem T S) :
    full M.mem T S := by
  obtain ⟨g, hg, eg⟩ := graph_exists_on S (B:=fun y => M.mem y T) vf hf
  obtain ⟨j, hj, ej⟩ := graph_exists_on T (B:=fun y => M.mem y S) (V.root M) hs
  refine ⟨hs, schroeder (M:=M) (A:=S) (B:=T) ⟨g, hg, ?_⟩ ⟨j, hj, ?_⟩⟩
  · intro x y hx hy e
    rw [read_spec hg (eg x hx), read_spec hg (eg y hy)] at e
    exact hi x y hx hy e
  · intro x y hx hy e
    rwa [read_spec hj (ej x hx), read_spec hj (ej y hy)] at e

theorem full_refl (M : Model.{u}) (S : M.obj) : full M.mem S S :=
  full_image (V.root M) (fun _ h => h) (fun _ _ _ _ e => e) (fun _ h => h)

private theorem full_reads {S T : M.obj} (h : full M.mem T S) :
    ∃ g, (∀ x, M.mem x S → M.mem (read M g x) T) ∧
      ∀ y, M.mem y T → ∃! x, M.mem x S ∧ read M g x = y := by
  obtain ⟨_, g, hg, onto⟩ := h
  have act (x) (hx : M.mem x S) :
      M.mem (read M g x) T ∧ app M.mem g x (read M g x) := by
    obtain ⟨y, ⟨hy, he⟩, _⟩ := hg.2 _ hx
    rw [read_spec hg he]
    exact ⟨hy, he⟩
  refine ⟨g, fun x hx => (act x hx).1, ?_⟩
  intro y hy
  obtain ⟨x, ⟨hx, hxy⟩, u⟩ := onto y hy
  refine ⟨x, ⟨hx, read_spec hg hxy⟩, ?_⟩
  rintro z ⟨hz, rfl⟩
  exact u _ ⟨hz, (act z hz).2⟩

theorem full_map {S T : M.obj} (h : full M.mem T S) :
    ∃ f : M.obj → M.obj, V (base M) f ∧ (∀ x, M.mem x S → M.mem (f x) T) ∧
      ∀ x y, M.mem x S → M.mem y S → f x = f y → x = y := by
  obtain ⟨g, hg, u⟩ := full_reads h
  refine ⟨read M g, (V.const g).rd (V.root M), hg, ?_⟩
  exact fun x y hx hy e => (u _ (hg y hy)).unique ⟨hx, e⟩ ⟨hy, rfl⟩

/-- Transport the two sides independently, retaining their tags. -/
theorem full_tagged {A B C D : M.obj} (ha : full M.mem A C) (hb : full M.mem B D) :
    full M.mem (tagged M A B) (tagged M C D) := by
  obtain ⟨f, hf, uf⟩ := full_reads ha
  obtain ⟨g, hg, ug⟩ := full_reads hb
  let R := fun z u => (∃ x, z = leftTag M x ∧ u = leftTag M (read M f x)) ∨
    (∃ y, z = rightTag M y ∧ u = rightTag M (read M g y))
  let F := fun z => pick M.empty (R z)
  have df : V (base M) F := by
    apply V.pick (r:=R) (V.const _)
    unfold R leftTag rightTag
    fo
  have left (x) : F (leftTag M x) = leftTag M (read M f x) := by
    apply pick_spec (p:=R (leftTag M x)) (.inl ⟨x, rfl, rfl⟩)
    rintro u (⟨y, e, rfl⟩|⟨y, e, _⟩)
    · rw [(op_inj (M:=M) e).2]
    · exact (tags_ne M _ _ e).elim
  have right (x) : F (rightTag M x) = rightTag M (read M g x) := by
    apply pick_spec (p:=R (rightTag M x)) (.inr ⟨x, rfl, rfl⟩)
    rintro u (⟨y, e, _⟩|⟨y, e, rfl⟩)
    · exact (tags_ne M _ _ e.symm).elim
    · rw [(op_inj (M:=M) e).2]
  obtain ⟨j, hj, act⟩ := graph_exists_on (tagged M C D)
    (B:=fun u => M.mem u (tagged M A B)) df (by
      intro z hz
      apply (mem_tagged M _ _ _).mpr
      rcases (mem_tagged M _ _ _).mp hz with ⟨x, hx, rfl⟩|⟨y, hy, rfl⟩
      · exact .inl ⟨_, hf x hx, left x⟩
      · exact .inr ⟨_, hg y hy, right y⟩)
  refine ⟨?_, j, hj, ?_⟩
  · intro u hu
    apply (mem_tagged M _ _ _).mpr
    rcases (mem_tagged M _ _ _).mp hu with ⟨x, hx, rfl⟩|⟨y, hy, rfl⟩
    · exact .inl ⟨_, ha.1 x hx, rfl⟩
    · exact .inr ⟨_, hb.1 y hy, rfl⟩
  intro u hu
  have eq (z) (hz : M.mem z (tagged M C D)) (h : app M.mem j z u) : F z = u :=
    (read_spec hj (act z hz)).symm.trans (read_spec hj h)
  rcases (mem_tagged M _ _ _).mp hu with ⟨x, hx, rfl⟩|⟨y, hy, rfl⟩
  · obtain ⟨a, ⟨ha, e⟩, unique⟩ := uf x hx
    have h := (mem_tagged M C D _).mpr (.inl ⟨a, ha, rfl⟩)
    refine ⟨leftTag M a, ⟨h, by rw [← e, ← left]; exact act _ h⟩, ?_⟩
    rintro z ⟨hz, appz⟩
    have u := eq z hz appz
    rcases (mem_tagged M _ _ _).mp hz with ⟨b, h, rfl⟩|⟨b, _, rfl⟩
    · rw [left] at u
      exact congrArg _ (unique b ⟨h, (op_inj (M:=M) u).2⟩)
    · rw [right] at u
      exact (tags_ne M _ _ u.symm).elim
  · obtain ⟨b, ⟨hb, e⟩, unique⟩ := ug y hy
    have h := (mem_tagged M C D _).mpr (.inr ⟨b, hb, rfl⟩)
    refine ⟨rightTag M b, ⟨h, by rw [← e, ← right]; exact act _ h⟩, ?_⟩
    rintro z ⟨hz, appz⟩
    have u := eq z hz appz
    rcases (mem_tagged M _ _ _).mp hz with ⟨a, _, rfl⟩|⟨a, h, rfl⟩
    · rw [left] at u
      exact (tags_ne M _ _ u).elim
    · rw [right] at u
      exact congrArg _ (unique a ⟨h, (op_inj (M:=M) u).2⟩)

end InvariantsUniversality.Chapter6.InternalJ
