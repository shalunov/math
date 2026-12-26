import IU632Data
import IU632Orbit
import IU632Perm
import IU632Tree

/-! The trace class of an unordered triple, and its realization in a block tree. -/
namespace InvariantsUniversality.Chapter6.InternalJ
open IU823FO IU823FO.TraceP
universe u
variable {M : Model.{u}} {t : M.obj} {x y z x' y' z' : Real M}

def Reps (t : M.obj) (x y z : Real M) :=
  Apart x y z ∧ ∀ a, M.mem a t ↔ a = cls x ∨ a = cls y ∨ a = cls z

private theorem distinct_iff (x y z : Real M) :
    Apart x y z ↔ cls x ≠ cls y ∧ cls x ≠ cls z ∧ cls y ≠ cls z := by
  simp only [Apart, ne_eq, cls_eq]

theorem triple_reps (h : triple M.mem (quot M) t) : ∃ x y z : Real M, Reps t x y z := by
  obtain ⟨hs, a, b, c, hab, hac, hbc, ht⟩ := h
  obtain ⟨x, rfl⟩ := (mem_quot M a).mp (hs a ((ht _).mpr (.inl rfl)))
  obtain ⟨y, rfl⟩ := (mem_quot M b).mp (hs b ((ht _).mpr (.inr (.inl rfl))))
  obtain ⟨z, rfl⟩ := (mem_quot M c).mp (hs c ((ht _).mpr (.inr (.inr rfl))))
  exact ⟨x, y, z, (distinct_iff _ _ _).mpr ⟨hab, hac, hbc⟩, ht⟩

private theorem Reps.rotate (h : Reps t x y z) : Reps t y z x := by
  obtain ⟨a, b, c⟩ := (distinct_iff _ _ _).mp h.1
  exact ⟨(distinct_iff _ _ _).mpr ⟨c, a.symm, b.symm⟩,
    fun u => (h.2 u).trans (or_comm.trans or_assoc)⟩

private theorem of_matches {p q : Fn M} (h : Matches p q) : F p q :=
  ⟨0, 0, fun i j => h (plus 0 i) (plus 0 j)⟩

/-- Once the first class agrees, only the last two classes can exchange places. -/
private theorem agree_first (h : Reps t x y z) (k : Reps t x' y' z')
    (ex : cls x = cls x') : F (P x y z) (P x' y' z') := by
  obtain ⟨xy, xz, yz⟩ := (distinct_iff _ _ _).mp h.1
  have ey := ((k.2 _).mp ((h.2 _).mpr (.inr (.inl rfl)))).resolve_left
    (fun e => xy (ex.trans e.symm))
  have ez := ((k.2 _).mp ((h.2 _).mpr (.inr (.inr rfl)))).resolve_left
    (fun e => xz (ex.trans e.symm))
  have hx := (cls_eq _ _).mp ex
  rcases ey with ey|ey
  · have e := ez.resolve_left fun e => yz (ey.trans e.symm)
    exact F.of_tail (tail h.1 hx ((cls_eq _ _).mp ey) ((cls_eq _ _).mp e))
  · have e := ez.resolve_right fun e => yz (ey.trans e.symm)
    have sw := (of_matches (match_swap x' y' z')).trans (of_matches (match_rot y' x' z'))
    exact (F.of_tail (tail h.1 hx ((cls_eq _ _).mp ey) ((cls_eq _ _).mp e))).trans sw.symm

theorem reps_congr (h : Reps t x y z) (k : Reps t x' y' z') :
    F (P x y z) (P x' y' z') := by
  rcases (k.2 _).mp ((h.2 _).mpr (.inl rfl)) with e|e|e
  · exact agree_first h k e
  · exact (agree_first h k.rotate e).trans (of_matches (match_rot x' y' z')).symm
  · exact (agree_first h k.rotate.rotate e).trans (of_matches (match_rot z' x' y'))

private theorem cls_in {s : M.obj} (hs : sub M.mem s (quot M))
    (hx : M.mem x.v (M.sUnion s)) : M.mem (cls x) s := by
  obtain ⟨a, ha, h⟩ := (M.union_spec _ _).mp hx
  obtain ⟨y, rfl⟩ := (mem_quot M a).mp (hs a ha)
  obtain ⟨_, n, hn, he⟩ := (mem_cls y x.v).mp h
  have eq : cls y = cls x := (cls_eq _ _).mpr
    ⟨⟨n, hn⟩, fun i hi => (bits_iff _ _ i).mpr (he i.v i.ok (nlt hi))⟩
  exact eq ▸ ha

theorem realize_reps {s : M.obj} {p : Fn M} (hs : sub M.mem s (quot M))
    (ht : ContainsTree (M := M) (M.sUnion s)) (hp : Inside p) (ha : Admissible p) :
    ∃ t, triple M.mem s t ∧ ∃ x y z : Real M, Reps t x y z ∧ P x y z = p := by
  obtain ⟨x, y, z, hx, hy, hz, h, e⟩ := tree_realize ht hp ha.1 ha.2
  let u := M.sUnion (M.pair (M.pair (cls x) (cls x)) (M.pair (cls y) (cls z)))
  have hu (a) : M.mem a u ↔ a = cls x ∨ a = cls y ∨ a = cls z := by
    simp only [u, M.union_spec, M.pair_spec, or_and_right, exists_or, exists_eq_left, or_self]
  obtain ⟨xy, xz, yz⟩ := (distinct_iff _ _ _).mp h
  refine ⟨u, ⟨?_, cls x, cls y, cls z, xy, xz, yz, hu⟩, x, y, z, ⟨h, hu⟩, e⟩
  intro a ha
  rcases (hu a).mp ha with rfl|rfl|rfl
  · exact cls_in hs hx
  · exact cls_in hs hy
  · exact cls_in hs hz

end InvariantsUniversality.Chapter6.InternalJ
