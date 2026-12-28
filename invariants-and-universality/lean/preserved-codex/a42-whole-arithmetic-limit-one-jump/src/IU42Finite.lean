/-
Bounded searches and sound finite approximations. Definedness is detected
only by a finite successful observation. A missing observation at a particular
stage is never read as a negative answer.
-/
import IU42Programs

set_option autoImplicit false
namespace IUA42

def Late (P : ℕ → Prop) : Prop := ∃ k, ∀ m ≥ k, P m

namespace Late
variable {P Q : ℕ → Prop}

theorem above (k : ℕ) : Late fun n => k ≤ n := ⟨k, fun _ h => h⟩
theorem always (p : ∀ n, P n) : Late P := ⟨0, fun n _ => p n⟩
theorem get (p : Late P) : ∃ n, P n := let ⟨k,h⟩ := p; ⟨k,h k le_rfl⟩
theorem mono (p : Late P) (h : ∀ n, P n → Q n) : Late Q :=
  let ⟨k,hk⟩ := p; ⟨k,fun n hn => h n (hk n hn)⟩
theorem and (p : Late P) (q : Late Q) : Late fun n => P n ∧ Q n := by
  obtain ⟨k,hk⟩ := p
  obtain ⟨l,hl⟩ := q
  exact ⟨max k l,fun n hn => ⟨hk n (le_trans (le_max_left ..) hn),
                             hl n (le_trans (le_max_right ..) hn)⟩⟩

theorem allLT {P : ℕ → ℕ → Prop} (b : ℕ) (h : ∀ i < b, Late (P i)) :
    Late fun k => ∀ i < b, P i k := by
  induction b with
  | zero => exact always fun k i hi => False.elim (Nat.not_lt_zero i hi)
  | succ b ih =>
    refine ((ih fun i hi => h i (by omega)).and (h b (by omega))).mono ?_
    intro k hk i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with he | rfl
    · exact hk.1 _ he
    · exact hk.2
end Late

def locate (f : ℕ → Bool) (k : ℕ) := (List.range k).findIdx f

theorem locate_le (f : ℕ → Bool) (k : ℕ) : locate f k ≤ k := by
  simpa [locate] using (List.findIdx_le_length (xs := List.range k) (p := f))

theorem locate_eq {f : ℕ → Bool} {k i : ℕ} (h : i < k) :
    locate f k = i ↔ f i = true ∧ ∀ j < i, f j = false := by
  simpa [locate, List.getElem_range, h] using (List.findIdx_eq (xs := List.range k) (p := f) (i := i) (by simpa))

theorem locate_before {f : ℕ → Bool} {k j : ℕ} (h : j < locate f k) : f j = false := by
  rcases Nat.lt_or_eq_of_le (locate_le f k) with hl | hl
  · exact ((locate_eq hl).mp rfl).2 j h
  · rw [hl] at h
    have he : (List.range k).findIdx f = (List.range k).length := by simpa [locate] using hl
    exact (List.findIdx_eq_length.mp he) j (List.mem_range.mpr h)

theorem locate_pr {α : Type} [Primcodable α] {c : α → ℕ} {p : α → ℕ → Bool}
    (hc : Primrec c) (hp : Primrec₂ p) : Primrec fun a => locate (p a) (c a) :=
  (Primrec.list_range.comp hc).list_findIdx hp

structure Tracks (p : Part ℕ) (a : ℕ → Option ℕ) : Prop where
  sound : ∀ {k v}, a k = some v → v ∈ p
  full : ∀ {v}, v ∈ p → Late fun k => a k = some v

theorem Tracks.total {a : ℕ → Option ℕ} {v : ℕ}
    (hs : ∀ {k w}, a k = some w → w = v) (hf : Late fun k => a k = some v) :
    Tracks (Part.some v) a :=
  ⟨fun h => Part.mem_some_iff.mpr (hs h), fun h => Part.mem_some_iff.mp h ▸ hf⟩

theorem Tracks.pure (n : ℕ) : Tracks (Part.some n) (fun _ => some n) :=
  total (fun h => (Option.some.inj h).symm) (Late.always fun _ => rfl)

theorem Tracks.bind {p : Part ℕ} {a : ℕ → Option ℕ} {q : ℕ → Part ℕ} {b : ℕ → ℕ → Option ℕ}
    (hp : Tracks p a) (hq : ∀ i, Tracks (q i) (b i)) :
    Tracks (p.bind q) fun k => (a k).bind fun i => b i k := by
  constructor
  · intro k v h
    obtain ⟨i,hi,hv⟩ := Option.bind_eq_some_iff.mp h
    exact Part.mem_bind_iff.mpr ⟨i,hp.sound hi,(hq i).sound hv⟩
  · intro v h
    obtain ⟨i,hi,hv⟩ := Part.mem_bind_iff.mp h
    exact ((hp.full hi).and ((hq i).full hv)).mono fun k hk =>
      Option.bind_eq_some_iff.mpr ⟨i,hk.1,hk.2⟩

def stop (v : Option ℕ) : Bool := v.getD 0 == 0
theorem stop_pr : Primrec stop :=
  Primrec.beq.comp (Primrec.option_getD.comp .id (.const 0)) (.const 0)

theorem stop_false {v : Option ℕ} : stop v = false ↔ ∃ z, v = some z ∧ z ≠ 0 := by
  cases v <;> simp [stop]

def seek (a : ℕ → Option ℕ) (k : ℕ) : Option ℕ :=
  let n := locate (fun j => stop (a j)) k
  if a n = some 0 then some n else none

theorem seek_pr {α : Type} [Primcodable α] {a : α → ℕ → Option ℕ} {k : α → ℕ}
    (ha : Primrec₂ a) (hk : Primrec k) : Primrec fun x => seek (a x) (k x) := by
  have hstop : Primrec₂ (fun x j => stop (a x j)) :=
    (stop_pr.comp (ha.comp .fst .snd)).to₂
  have hn := locate_pr hk hstop
  exact Primrec.ite (Primrec.eq.comp (ha.comp .id hn) (.const (some 0)))
    (Primrec.option_some.comp hn) (.const none)

theorem seek_sound {a : ℕ → Option ℕ} {k n : ℕ} (h : seek a k = some n) :
    a n = some 0 ∧ ∀ j < n, ∃ z, a j = some z ∧ z ≠ 0 := by
  simp only [seek] at h
  split at h
  · cases Option.some.inj h
    exact ⟨by assumption,fun _ hj => stop_false.mp (locate_before (f := fun j => stop (a j)) hj)⟩
  · contradiction

theorem seek_hit {a : ℕ → Option ℕ} {k n : ℕ} (h : n < k) (hn : a n = some 0)
    (hj : ∀ j < n, ∃ z, a j = some z ∧ z ≠ 0) : seek a k = some n := by
  have hl : locate (fun j => stop (a j)) k = n :=
    (locate_eq h).mpr ⟨by simp [stop,hn],fun j h' => stop_false.mpr (hj j h')⟩
  simp [seek,hl,hn]

theorem Tracks.search {p : ℕ → Part ℕ} {a : ℕ → ℕ → Option ℕ} (h : ∀ j, Tracks (p j) (a j)) :
    Tracks (Nat.rfind fun n => (fun m => decide (m = 0)) <$> p n)
      fun k => seek (fun i => a i k) k := by
  constructor
  · intro k n hn
    obtain ⟨hz,hprior⟩ := seek_sound hn
    refine Nat.mem_rfind.mpr ⟨Part.mem_map_iff _ |>.mpr ⟨0,(h n).sound hz,rfl⟩, ?_⟩
    intro j hj
    obtain ⟨z,hz,hnz⟩ := hprior j hj
    exact (Part.mem_map_iff _).mpr ⟨z,(h j).sound hz,by simp [hnz]⟩
  · intro n hn
    obtain ⟨h0,hlt⟩ := Nat.mem_rfind.mp hn
    obtain ⟨z,hz,he⟩ := (Part.mem_map_iff _).mp h0
    have hz0 : z = 0 := of_decide_eq_true he
    subst z
    have hall : Late (fun k => ∀ i < n, ∃ z, a i k = some z ∧ z ≠ 0) := by
      apply Late.allLT n
      intro i hi
      obtain ⟨v,hv,he⟩ := (Part.mem_map_iff _).mp (hlt hi)
      exact ((h i).full hv).mono fun k hk => ⟨v,hk,of_decide_eq_false he⟩
    exact ((Late.above (n+1)).and (((h n).full hz).and hall)).mono
      fun k hk => seek_hit hk.1 hk.2.1 hk.2.2

end IUA42
