import IU881Grid
/-! Open sections at even levels and the exceptional open set of heavy
first coordinates. All witness sets are separated in the same model. -/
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


def excess (O : M.obj) (k : N M) :=
  cut M (cross M M.omega (M.power M.omega)) fun t =>
    ∃ (m : N M) (x : M.obj), t = M.ordered (plus k m).v x ∧ heavy O x k m

theorem excess_mem (O : M.obj) (k : N M) (s : M.sub w n.v) :
    M.mem (M.ordered n.v w) (excess O k) ↔ ∃ m, n = plus k m ∧ heavy O w k m := by
  unfold excess
  rw [mem_cut _ (by repeat' first | with_reducible apply heavyD | fs881)]
  constructor
  · rintro ⟨_,m,x,e,h⟩
    obtain ⟨u,rfl⟩ := op_inj (M:=M) e
    exact ⟨m,N.ext u,h⟩
  · rintro ⟨m,h,e⟩
    exact ⟨in_cross n.ok ((M.power_spec _ _).mpr (fun _ x => Slots.nat_sub _ _ (s _ x))),
      m,w,by rw [h],e⟩

theorem excess_budget (b : budget M O (ev k)) : budget M (excess O k) k := by
  intro m
  let X := level (excess O k) (plus k m)
  have s : M.sub X (words (plus k m)) := fun x h =>
    (in_words _ _).mpr ((level_mem _ _ _).mp h).1
  have h (x) (hx : M.mem x X) : heavy O x k m := by
    obtain ⟨_,l,u,t,v,g,j⟩ := (level_mem _ _ _).mp hx
    obtain ⟨i,rfl,e⟩ := (excess_mem O k g).mp v
    have le := (total i m).resolve_right (fun q => nlt u (strictR k q))
    exact heavy_mono (heavy_same (fun _ r => (j _ r).symm) e) le
  obtain ⟨f,d⟩ := grid_bound b s h
  exact ⟨f,fun x hx => (in_words _ _).mp (d.1 _ ((level_mem _ _ _).mpr hx)),
    fun x y hx hy => d.2 _ _ ((level_mem _ _ _).mpr hx) ((level_mem _ _ _).mpr hy)⟩

def sliceOpen (M : Model.{u}) (O x : M.obj) :=
  cut M (cross M M.omega (M.power M.omega)) fun t =>
    ∃ (n : N M) (w : M.obj), t = M.ordered n.v w ∧ M.mem w (vertical O x n)

theorem sliceV (a : V A f) (b : V A g) :
    V A fun z => sliceOpen M (f z) (g z) := by
  apply vcut (V.const _)
  apply D.exN; apply D.ex; apply D.and; · sets881
  exact (V.last _).mem (vertV a.up.up.up b.up.up.up (Num.norm (V.last _).up))

theorem slice_mem (O x : M.obj) (s : M.sub w n.v) :
    M.mem (M.ordered n.v w) (sliceOpen M O x) ↔ M.mem w (vertical O x n) := by
  unfold sliceOpen
  rw [mem_cut _ (by repeat' first | with_reducible apply vertV | fs881)]
  constructor
  · rintro ⟨_,m,v,e,h⟩
    obtain ⟨u,rfl⟩ := op_inj (M:=M) e
    obtain rfl := N.ext u
    exact h
  · exact fun h => ⟨in_cross n.ok ((M.power_spec _ _).mpr
      (fun _ a => Slots.nat_sub _ _ (s _ a))),n,w,rfl,h⟩

theorem slice_seen (h : seen M (sliceOpen M O X) w n) : M.mem w (vertical O X n) := by
  obtain ⟨s,m,u,t,p,g,e⟩ := h
  have v := ((vert_mem _ _ _ _).mp ((slice_mem O X g).mp p)).2
  exact (vert_mem _ _ _ _).mpr ⟨s,seen_carry
    (weave_agree u (fun _ _ => Iff.rfl) (fun _ a => (e _ a).symm))
    (twice_mono u) (weave_sub _ _ _) v⟩

theorem slice_budget (e : ¬ ∃ n, hit M (excess O k) X n) :
    budget M (sliceOpen M O X) k := by
  intro m
  let n := plus k m
  have s : M.sub (vertical O X n) (words n) := fun x h =>
    (in_words _ _).mpr ((vert_mem _ _ _ _).mp h).1
  rcases compare n _ (words m) s with ⟨f,h⟩|⟨f,h,_⟩
  · exact ⟨f,fun _ q => (in_words _ _).mp (h.1 _ (slice_seen q)),
      fun _ _ q t => h.2 _ _ (slice_seen q) (slice_seen t)⟩
  have h' : heavy O (pre n X) k m := heavy_same (pre_same n X).rev ⟨f,h⟩
  exact (e ⟨n,_,(excess_mem O k (pre_ext n X).1).mpr ⟨m,rfl,h'⟩,pre_ext n X⟩).elim

theorem slice_hit (x y : Real M) (h : hit M O (join x y).v n) :
    hit M (sliceOpen M O x.v) y.v n := by
  have s := pre_ext n y.v
  refine ⟨_,(slice_mem _ _ s.1).mpr ((vert_mem _ _ _ _).mpr ⟨s.1,weave_sub _ _ _,n,leP n n,?_⟩),s⟩
  have e := (weave_join n x y).rev.chain
    (weave_agree (refl n) (fun _ _ => Iff.rfl) (pre_same _ _).rev)
  exact (e.mono (leP n n)).carry h

end IU881.Freeze
