import Mask922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

def bit (n : ℕ) : ℕ := if left n = 1 then 1 else 0

theorem pr_bit : Primrec bit :=
  Primrec.ite (Primrec.eq.comp pl (Primrec.const 1)) (Primrec.const 1) (Primrec.const 0)

def unpack (a : S) := (a.map bit,a.map right)

theorem pr_unpack : Primrec unpack :=
  (Primrec.list_map Primrec.id (Primrec₂.mk (pr_bit.comp Primrec.snd))).pair
    (Primrec.list_map Primrec.id (Primrec₂.mk (pr.comp Primrec.snd)))

theorem unpack_pref (x : X) (n : ℕ) :
    unpack (pref x n) = (pref (flat (proj x)) n,pref (right ∘ x) n) := by
  have e : bit ∘ x = flat (proj x) := by
    funext i
    by_cases e : (x i).unpair.1 = 1 <;> simp [bit,left,flat,proj,e]
    rw [beq_eq_false_iff_ne.mpr e]
    rfl
  simp [unpack,pref,e]

def analytic (C : Set W) := ∃ t : S × S → Prop, ComputablePred t ∧
  ∀ w, w ∈ C ↔ ∃ z : X, ∀ n, t (pref (flat w) n,pref z n)

def domain (t : S × S → Prop) : Set X := {x | ∀ n, t (unpack (pref x n))}

theorem rc_domain {t : S × S → Prop} (h : ComputablePred t) : rc (domain t) :=
  ⟨_,pre h pr_unpack,fun _ => Iff.rfl⟩

theorem prod_domain (t : S × S → Prop) (w : W) (z : X) :
    prod w z ∈ domain t ↔ ∀ n, t (pref (flat w) n,pref z n) := by
  have e : right ∘ prod w z = z := by funext i; simp [right,prod]
  simp only [domain,Set.mem_ofPred_eq,unpack_pref,proj_prod,e]

theorem image_domain (t : S × S → Prop) (w : W) :
    w ∈ proj '' domain t ↔ ∃ z : X, ∀ n, t (pref (flat w) n,pref z n) := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨right ∘ x,fun n => by rw [← unpack_pref]; exact hx n⟩
  rintro ⟨z,hz⟩
  exact ⟨prod w z,(prod_domain _ _ _).mpr hz,proj_prod _ _⟩

def scan (i m : ℕ) (z : S) : S :=
  (List.range m).map fun j => z.getD (pair i j) 0

def frame (i m : ℕ) (x z : S) : S :=
  (List.range m).map fun j =>
    if left j = 0 then i else if left j = 1 then x.getD (right j) 0
    else z.getD (pair i (right j)) 0

variable {α : Type} [Primcodable α] {i m : α → ℕ} {x z : α → S}

theorem pr_scan (hi : Primrec i) (hm : Primrec m) (hz : Primrec z) :
    Primrec (fun a => scan (i a) (m a) (z a)) :=
  Primrec.list_map (Primrec.list_range.comp hm)
    (Primrec₂.mk ((Primrec.list_getD 0).comp (hz.comp Primrec.fst)
      (Primrec₂.natPair.comp (hi.comp Primrec.fst) Primrec.snd)))

theorem pr_frame (hi : Primrec i) (hm : Primrec m) (hx : Primrec x) (hz : Primrec z) :
    Primrec (fun a => frame (i a) (m a) (x a) (z a)) := by
  refine Primrec.list_map (Primrec.list_range.comp hm) (Primrec₂.mk ?_)
  exact Primrec.ite (Primrec.eq.comp (pl.comp Primrec.snd) (Primrec.const 0))
    (hi.comp Primrec.fst) (Primrec.ite
      (Primrec.eq.comp (pl.comp Primrec.snd) (Primrec.const 1))
      ((Primrec.list_getD 0).comp (hx.comp Primrec.fst) (pr.comp Primrec.snd))
      ((Primrec.list_getD 0).comp (hz.comp Primrec.fst)
        (Primrec₂.natPair.comp (hi.comp Primrec.fst) (pr.comp Primrec.snd))))

theorem scan_eq (i m l : ℕ) (z : X) (h : pair i m ≤ l) :
    scan i m (pref z l) = pref (lane z i) m := by
  apply List.map_congr_left
  intro j hj
  exact get z ((pair_lt_pair_right i (List.mem_range.mp hj)).trans_le h)

theorem frame_eq (i m l : ℕ) (x z : X) (h : pair i m ≤ l) :
    frame i m (pref x l) (pref z l) = pref (tape i x (lane z i)) m := by
  apply List.map_congr_left
  intro j hj
  have hj' := (unpair_right_le j).trans_lt (List.mem_range.mp hj)
  have hx := get x (hj'.trans_le ((right_le_pair i m).trans h))
  have hz := get z ((pair_lt_pair_right i hj').trans_le h)
  simp only [left,right,hx,hz,tape,join]
  cases j.unpair.1 with
  | zero => rfl
  | succ n => cases n <;> rfl

def test (t : ℕ × S → Prop) (a : S × S) : Prop :=
  let i := left a.1.length
  let m := right a.1.length
  t (i,scan i (left m) a.2) ∨ graphAcceptCheck (frame i (right m) a.1 a.2) = true

theorem test_comp {t : ℕ × S → Prop} (h : ComputablePred t) : ComputablePred (test t) := by
  have l : Primrec (fun a : S × S => a.1.length) := Primrec.list_length.comp Primrec.fst
  have i := pl.comp l
  have m := pr.comp l
  exact disj (pre h (i.pair (pr_scan i (pl.comp m) Primrec.snd)))
    (Primrec.eq.comp (graphAcceptCheck_pr.comp
      (pr_frame i (pr.comp m) Primrec.fst Primrec.snd)) (Primrec.const true)).computablePred

theorem test_at (t : ℕ × S → Prop) (x z : X) (i a b : ℕ) :
    test t (pref x (pair i (pair a b)),pref z (pair i (pair a b))) ↔
    t (i,pref (lane z i) a) ∨
      graphAcceptCheck (pref (tape i x (lane z i)) b) = true := by
  have mono : Monotone (pair i) :=
    (show StrictMono (pair i) from fun _ _ l => pair_lt_pair_right i l).monotone
  simp only [test,left,right,len,unpair_pair,
    scan_eq i a _ z (mono (left_le_pair a b)),frame_eq i b _ x z (mono (right_le_pair a b))]

def coIndex (R : Set ℕ) (t : ℕ × S → Prop) :=
  ComputablePred t ∧ ∀ i, i ∉ R ↔ ∃ z : X, ∀ n, t (i,pref z n)

def C (R : Set ℕ) (L : ℕ → Q) := {w : W | ∀ i ∈ R, w ∈ D (L i)}

def N (t : ℕ × S → Prop) := domain (test t)

variable {R : Set ℕ} {L : ℕ → Q} {t : ℕ × S → Prop}

theorem common_rc (h : coIndex R t) : rc (N t) := rc_domain (test_comp h.1)

theorem common_image (h : coIndex R t) (hc : ∀ i ∈ R, GraphCode i (tags (L i))) :
    proj '' N t = C R L := by
  ext w
  rw [N,image_domain]
  constructor
  · rintro ⟨z,hz⟩ i hi
    by_contra he
    obtain ⟨b,hb⟩ := (graphReject_iff (hc i hi) w).mpr he (lane z i)
    exact (h.2 i).mpr ⟨lane z i,fun a =>
      ((test_at t (flat w) z i a b).mp (hz _)).resolve_right
        (fun f => Bool.false_ne_true (hb.symm.trans f))⟩ hi
  · intro hw
    have e (i : ℕ) : ∃ u : X, ∀ a b, t (i,pref u a) ∨
        graphAcceptCheck (pref (tape i (flat w) u) b) = true := by
      by_cases hi : i ∈ R
      · obtain ⟨u,hu⟩ := (graphAccept_iff (hc i hi) w).mpr (hw i hi)
        exact ⟨u,fun _ b => .inr (hu b)⟩
      obtain ⟨u,hu⟩ := (h.2 i).mp hi
      exact ⟨u,fun a _ => .inl (hu a)⟩
    choose u hu using e
    refine ⟨join u,fun m => ?_⟩
    have g (i a b : ℕ) := (test_at t (flat w) (join u) i a b).mpr
      (by rw [lane_join]; exact hu i a b)
    simpa only [pair_unpair] using g m.unpair.1 m.unpair.2.unpair.1 m.unpair.2.unpair.2

theorem common_analytic (h : coIndex R t) (hc : ∀ i ∈ R, GraphCode i (tags (L i))) :
    analytic (C R L) := by
  rw [← common_image h hc]
  exact ⟨test t,test_comp h.1,image_domain _⟩

theorem common_sat {x y : W} (e : F x y) (hx : x ∈ C R L) : y ∈ C R L :=
  fun i hi => sat_D e (hx i hi)

theorem common_cube (h : Chain L) (g : ∀ i, Condition (L i)) :
    Ext (lower L) ⊆ C R L :=
  fun w hw i _ => (lower_below h g i).mono (saturation.mpr ⟨w,hw,F.refl w⟩)

end IU922
