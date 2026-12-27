import IU881Lower
import J821Residual
/-! Transport the numeric cover used by the public internal selector
to the original subset-word budget at every internal level. -/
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

open IU821FO

def decode (n u : N M) := cut M n.v fun i => bool (look u (asN M i)) = 1

theorem decodeV (a : Num A i) (b : Num A j) : V A fun z => decode (i z) (j z) :=
  vcut a.v (((b.up.look (Num.norm (V.last _))).bool).eq (Num.const _))

theorem decode_mem (n u : N M) (t : M.obj) :
    M.mem t (decode n u) ↔ M.mem t n.v ∧ bool (look u (asN M t)) = 1 :=
  mem_cut _ ((((Num.const u).look (Num.norm (V.root M))).bool).eq (Num.const _)) _

theorem decode_sub (n u : N M) : M.sub (decode n u) n.v :=
  fun _ h => ((decode_mem _ _ _).mp h).1

theorem decode_same (x : Real M) (n : N M) : same n (decode n (Cyl x n)) x.v := by
  intro i hi
  rw [decode_mem,and_iff_right (show M.mem i.v n.v from hi),asN_v,Cyl,
      look_tab (bitIn _) hi,bit_bool,is_bit]

theorem as_agree {x y : Real M} (e : same n x.v y.v) : Agree x y n := by
  intro i h
  unfold bit; rw [e i h]

theorem decode_inj (a : Level n m) (b : Level n k) (e : decode n m = decode n k) : m=k := by
  obtain ⟨x,rfl⟩ := a
  obtain ⟨y,rfl⟩ := b
  apply cyl_eq; apply as_agree
  exact (decode_same x n).rev.chain (by rw [e]; exact decode_same _ _)

theorem as_view (a : M.sub w n.v) : (view M w).v = w :=
  congrArg Real.v (view_eq (⟨w,fun _ h => Slots.nat_sub _ _ (a _ h)⟩ : Real M))

def numeric (B : Real M) (k : N M) :=
  cut M (cross M M.omega (M.power M.omega)) fun z =>
    ∃ (n : N M) (w : M.obj), z = M.ordered n.v w ∧ stage B k n (view M w)

theorem numeric_mem (B : Real M) (k : N M) (s : M.sub w n.v) :
    M.mem (M.ordered n.v w) (numeric B k) ↔ stage B k n (view M w) := by
  unfold numeric
  rw [mem_cut _ (by repeat' first | with_reducible apply stageD | fs881)]
  constructor
  · rintro ⟨_,m,u,t,h⟩
    obtain ⟨e,rfl⟩ := op_inj (M:=M) t
    obtain rfl := N.ext e
    exact h
  · exact fun h => ⟨in_cross n.ok ((M.power_spec _ _).mpr
      (fun _ a => Slots.nat_sub _ _ (s _ a))),n,w,rfl,h⟩

theorem from_open {B x : Real M} (h : OpenAt B k x) : ∃ n, hit M (numeric B k) x.v n := by
  obtain ⟨n,t⟩ := (covered _ _ _).mp h
  have s := pre_ext n x.v
  refine ⟨n,_,(numeric_mem B k s.1).mpr (stageL _ _ _ x _ (as_agree ?_) t),s⟩
  rw [as_view s.1]
  exact (pre_same _ _).rev

theorem to_hit {B : Real M} (h : seen M (numeric B k) w n) :
    Hit B k n (word n w) := by
  obtain ⟨s,l,u,t,b,g,a⟩ := h
  have p := (numeric_mem _ _ g).mp b
  refine ⟨view M w,rfl,stage_mono u _ (stageL _ _ _ _ _ (as_agree ?_) p)⟩
  rw [as_view s,as_view g]; exact fun _ e => (a _ e).symm

theorem numeric_bound {B : Real M} (h : Bound B k) : budget M (numeric B k) k := by
  intro m
  let n := plus k m
  have c : charge B k n ≤ pow m := by
    apply cancel_stretch (n:=k)
    unfold pow; rw [← stretch_assoc,comm m k]
    exact (bound_iff _ _).mp h n
  obtain ⟨f,v,g⟩ := (embeds_iff (hit_count B k n) (level_count m)).mpr c
  let q := fun w => decode m (val M f (word n w))
  have d : V (base M) q :=
    decodeV (Num.const _) ((FnV.rd (V.const _)).call (wordN (Num.const _) (V.root _)))
  refine ⟨graphOn M (words n) q,fun w a => ?_,fun x y a b e => ?_⟩
  · rw [rd_graph d ((in_words _ _).mpr a.1)]; exact decode_sub _ _
  · rw [rd_graph d ((in_words _ _).mpr a.1),rd_graph d ((in_words _ _).mpr b.1)] at e
    have u := to_hit a
    have t := to_hit b
    exact (word_unique a.1 b.1 (g _ _ u t (decode_inj (v _ u) (v _ t) e))).2

theorem thin_to_fair {p : Real M → Prop} (h : ∀ k, Thin p k) : Fair M fun z => ¬ p z := by
  intro k
  obtain ⟨B,b,t⟩ := h k
  exact ⟨_,numeric_bound b,fun z hz => from_open (t z (Classical.byContradiction hz))⟩

end IU881.Freeze
