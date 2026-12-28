/-
The finite universal simulation and its use with a possibly partial
intermediate oracle. We make no assumption on incorrect candidates.
-/
import IU42Acceptable

set_option autoImplicit false
namespace IUA42

def first (a : ℕ → Option ℕ) (k : ℕ) : Option ℕ :=
  a (locate (fun j => (a j).isSome) k)

theorem first_pr {α : Type} [Primcodable α] {a : α → ℕ → Option ℕ} {k : α → ℕ}
    (ha : Primrec₂ a) (hk : Primrec k) : Primrec fun x => first (a x) (k x) := by
  have hp : Primrec₂ (fun x j => (a x j).isSome) :=
    (Primrec.option_isSome.comp (ha.comp .fst .snd)).to₂
  exact ha.comp .id (locate_pr hk hp)

theorem first_congr {a b : ℕ → Option ℕ} {k : ℕ} (h : ∀ i ≤ k, a i = b i) :
    first a k = first b k := by
  have he : locate (fun j => (a j).isSome) k = locate (fun j => (b j).isSome) k := by
    rcases Nat.lt_or_eq_of_le (locate_le (fun j => (a j).isSome) k) with hl | hl
    · symm
      rw [locate_eq hl]
      obtain ⟨hm,hp⟩ := (locate_eq hl).mp rfl
      refine ⟨?_,fun j hj => ?_⟩
      · rw [← h _ hl.le]; exact hm
      · rw [← h j (le_of_lt (lt_trans hj hl))]; exact hp j hj
    · rw [hl]
      symm
      have hempty := (List.findIdx_eq_length (p := fun j => (a j).isSome)
        (xs := List.range k)).mp (by simpa [locate] using hl)
      simpa [locate] using (List.findIdx_eq_length (p := fun j => (b j).isSome)
        (xs := List.range k)).mpr (fun j hj => by
          rw [← h j (List.mem_range.mp hj).le]
          exact hempty j hj)
  unfold first
  rw [he]
  exact h _ (locate_le _ _)

theorem first_tracks (a : ℕ → Option ℕ) : Tracks (Nat.rfindOpt a) (first a) := by
  constructor
  · intro k v hv
    unfold first at hv
    refine Part.mem_bind_iff.mpr ⟨locate (fun j => (a j).isSome) k, ?_, Part.mem_coe.mpr hv⟩
    refine Nat.mem_rfind.mpr ⟨?_,fun {j} hj => ?_⟩
    · simp [hv]
    · simpa using (locate_before (f := fun i => (a i).isSome) hj).symm
  · intro v hv
    obtain ⟨n,hn,hm⟩ := Part.mem_bind_iff.mp hv
    obtain ⟨h0,hprev⟩ := Nat.mem_rfind.mp hn
    have hhit : (a n).isSome = true := (Part.mem_some_iff.mp h0).symm
    have hfalse (j) (hj : j < n) : (a j).isSome = false := (Part.mem_some_iff.mp (hprev hj)).symm
    refine ⟨n+1,fun k hk => ?_⟩
    dsimp only [first]
    rw [(locate_eq (f := fun i => (a i).isSome) (show n < k from hk)).mpr ⟨hhit,hfalse⟩]
    exact Part.mem_coe.mp hm

def smallTrial (e i : ℕ) (L : List ℕ) (w : ℕ) :=
  tryAt e i (L.take w.unpair.1) w.unpair.2

def sim (e i : ℕ) (L : List ℕ) : Option ℕ := first (smallTrial e i L) L.length

theorem sim_pr : Primrec fun z : ℕ × ℕ × List ℕ => sim z.1 z.2.1 z.2.2 := by
  have h : Primrec₂ (fun (z : ℕ × ℕ × List ℕ) w => smallTrial z.1 z.2.1 z.2.2 w) :=
    (tryAt_pr.comp ((Primrec.fst.comp .fst).pair
      ((Primrec.fst.comp (Primrec.snd.comp .fst)).pair
        ((Primrec.list_take.comp (Primrec.fst.comp (Primrec.unpair.comp .snd))
          (Primrec.snd.comp (Primrec.snd.comp .fst))).pair
          (Primrec.snd.comp (Primrec.unpair.comp .snd)))))).to₂
  exact first_pr h (Primrec.list_length.comp (Primrec.snd.comp .snd))

theorem sim_comp {α : Type} [Primcodable α] {e i : α → ℕ} {l : α → List ℕ}
    (he : Primrec e) (hi : Primrec i) (hl : Primrec l) :
    Primrec fun z => sim (e z) (i z) (l z) := by
  have h := sim_pr.comp (he.pair (hi.pair hl))
  exact h

theorem sim_tracks (y : Tape) (e i : ℕ) : Tracks (phi y e i) fun k => sim e i (pref y k) := by
  have he : (fun k => sim e i (pref y k)) = first (trial y e i) := by
    funext k
    simp only [sim,pref_len]
    apply first_congr
    intro w hw
    rw [smallTrial,pref_take y (le_trans (Nat.unpair_left_le w) hw)]
    rfl
  rw [he]
  exact first_tracks _

theorem sim_iff (y : Tape) (e i v : ℕ) :
    v ∈ phi y e i ↔ ∃ k, sim e i (pref y k) = some v :=
  ⟨fun h => ((sim_tracks y e i).full h).get, fun ⟨_,h⟩ => (sim_tracks y e i).sound h⟩

/-- 0 requests the raw tape. j+1 requests column j. -/
def slot (m i : ℕ) : ℕ := if m = 0 then i else Nat.pair (m - 1) i
@[simp] theorem slot_zero (i) : slot 0 i = i := rfl
@[simp] theorem slot_succ (j i) : slot (j+1) i = Nat.pair j i := by simp [slot]

theorem slot_pr : Primrec₂ slot :=
  (Primrec.ite (Primrec.eq.comp .fst (.const 0)) .snd
    (Primrec₂.natPair.comp (Primrec.nat_sub.comp .fst (.const 1)) .snd)).to₂

def Serves (y : Tape) (p m : ℕ) (x : Tape) : Prop :=
  ∀ k, (x k).toNat ∈ phi y p (slot m k)

def cut (p m : ℕ) (L : List ℕ) : ℕ :=
  locate (fun i => (sim p (slot m i) L).isNone) L.length

def sub (p m : ℕ) (L : List ℕ) : List ℕ :=
  (List.range (cut p m L)).map fun i => (sim p (slot m i) L).getD 0

theorem sub_pr : Primrec fun z : ℕ × ℕ × List ℕ => sub z.1 z.2.1 z.2.2 := by
  have hs : Primrec₂ (fun (z : ℕ × ℕ × List ℕ) i => sim z.1 (slot z.2.1 i) z.2.2) :=
    (sim_comp (Primrec.fst.comp .fst)
      (slot_pr.comp (Primrec.fst.comp (Primrec.snd.comp .fst)) .snd)
      (Primrec.snd.comp (Primrec.snd.comp .fst))).to₂
  have hempty : Primrec (@Option.isNone ℕ) := by
    exact (Primrec.not.comp Primrec.option_isSome).of_eq fun a => by cases a <;> rfl
  have hn : Primrec₂ (fun (z : ℕ × ℕ × List ℕ) i => (sim z.1 (slot z.2.1 i) z.2.2).isNone) :=
    (hempty.comp (hs.comp .fst .snd)).to₂
  have hc := locate_pr (Primrec.list_length.comp (Primrec.snd.comp .snd)) hn
  exact (Primrec.list_range.comp hc).list_map
    (Primrec.option_getD.comp (hs.comp .fst .snd) (.const 0)).to₂

theorem sub_comp {α : Type} [Primcodable α] {p m : α → ℕ} {l : α → List ℕ}
    (hp : Primrec p) (hm : Primrec m) (hl : Primrec l) :
    Primrec fun z => sub (p z) (m z) (l z) := by
  have h := sub_pr.comp (hp.pair (hm.pair hl))
  exact h

variable {x y : Tape} {p m : ℕ}
theorem Serves.sub_eq (h : Serves y p m x) (k : ℕ) :
    sub p m (pref y k) = pref x (cut p m (pref y k)) := by
  apply List.map_congr_left
  intro i hi
  have hn := locate_before (f := fun j => (sim p (slot m j) (pref y k)).isNone)
    (List.mem_range.mp hi)
  cases he : sim p (slot m i) (pref y k) with
  | none => simp [he] at hn
  | some v => exact Part.mem_unique ((sim_tracks y _ _).sound he) (h i)

theorem Serves.long (h : Serves y p m x) (b : ℕ) :
    Late fun k => b ≤ cut p m (pref y k) := by
  have hu : Late fun k => ∀ i < b, sim p (slot m i) (pref y k) = some (x i).toNat :=
    Late.allLT b fun i _ => (sim_tracks y _ _).full (h i)
  refine ((Late.above b).and hu).mono fun k hk => ?_
  by_contra! hl
  have hj : cut p m (pref y k) < (pref y k).length := by
    rw [pref_len]; exact lt_of_lt_of_le hl hk.1
  have he := ((locate_eq hj).mp rfl).1
  change (sim p (slot m (cut p m (pref y k))) (pref y k)).isNone = true at he
  simp [hk.2 _ hl] at he

theorem Serves.track (h : Serves y p m x) (e i : ℕ) :
    Tracks (phi x e i) fun k => sim e i (sub p m (pref y k)) := by
  constructor
  · intro k v hv
    rw [h.sub_eq] at hv
    exact (sim_tracks x e i).sound hv
  · intro v hv
    obtain ⟨b,hb⟩ := (sim_tracks x e i).full hv
    exact (h.long b).mono fun k hk => by rw [h.sub_eq]; exact hb _ hk

end IUA42
