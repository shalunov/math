/-
Uniform bounded folds and total searches on a family. For each step
the same prefix is supplied to every subcomputation. Eventual success
is proved pointwise, with no uniform bound on the stage.
-/
import IU42Families

set_option autoImplicit false
noncomputable section
namespace IUA42.Uniform

variable {Z α : Type} [Primcodable α] {Y : Z → Tape}

def loop (a : (α × ℕ × ℕ) × List ℕ → Option ℕ) (z : α × List ℕ) (n : ℕ) :=
  Nat.rec (motive := fun _ => Option ℕ) (some 0)
    (fun j ih => ih.bind fun v => a ((z.1,j,v),z.2)) n

theorem loop_pr {a : (α × ℕ × ℕ) × List ℕ → Option ℕ} (ha : Primrec a)
    {k : α → ℕ} (hk : Primrec k) :
    Primrec (fun z : α × List ℕ => loop a z (k z.1)) := by
  let step := fun (z : α × List ℕ) (u : ℕ × Option ℕ) =>
    u.2.bind fun v => a ((z.1,u.1,v),z.2)
  have hs : Primrec₂ step :=
    ((Primrec.snd.comp .snd).option_bind
      (ha.comp (((Primrec.fst.comp (Primrec.fst.comp .fst)).pair
        ((Primrec.fst.comp (Primrec.snd.comp .fst)).pair .snd)).pair
        (Primrec.snd.comp (Primrec.fst.comp .fst)))).to₂).to₂
  exact Primrec.nat_rec' (hk.comp .fst) (.const (some 0)) hs

theorem iterate {f : Z → α × ℕ × ℕ → ℕ} {k : α → ℕ}
    (hf : Uniform Y f) (hk : Primrec k) :
    Uniform Y fun z i => Nat.rec (motive := fun _ => ℕ) 0
      (fun j v => f z (i,j,v)) (k i) := by
  obtain ⟨a,ha,ht⟩ := hf
  refine ⟨_,loop_pr ha hk,fun z i => ?_⟩
  dsimp only
  induction k i with
  | zero => exact Observes.pure 0
  | succ n ih =>
    exact ih.bind (b := fun v u => a ((i,n,v),pref (Y z) u)) (ht z _)

def flag (b : Bool) : ℕ := bif b then 0 else 1

theorem flag_tracks {v : Bool} {a : ℕ → Option Bool} (h : Observes v a) :
    Tracks (Part.some (flag v)) fun k => (a k).bind (fun b => some (flag b)) :=
  let t := h.bind (b := fun b _ => some (flag b)) (Observes.pure (flag v))
  Tracks.total (fun hu => t.sound hu) t.full

theorem least {p : Z → α × ℕ → Bool} (hp : Uniform Y p)
    (ht : ∀ z i, ∃ n, p z (i,n) = true) :
    Uniform Y fun z i => Nat.find (ht z i) := by
  obtain ⟨a,ha,hp⟩ := hp
  let f := fun (q : α × List ℕ) (j : ℕ) => (a ((q.1,j),q.2)).bind fun b => some (flag b)
  have hf : Primrec₂ f :=
    ((ha.comp (((Primrec.fst.comp .fst).pair .snd).pair (Primrec.snd.comp .fst))).option_bind
      (Primrec.option_some.comp ((Primrec.dom_bool flag).comp .snd)).to₂).to₂
  refine ⟨_,seek_pr hf (Primrec.list_length.comp .snd),fun z i => ?_⟩
  dsimp only [f]
  simp only [pref_len]
  have hsearch := Tracks.search (p := fun j => Part.some (flag (p z (i,j))))
    (a := fun j k => (a ((i,j),pref (Y z) k)).bind fun b => some (flag b))
    (fun j => flag_tracks (hp z (i,j)))
  refine Observes.ofTracks hsearch (Nat.mem_rfind.mpr ⟨?_,?_⟩)
  · simp [Nat.find_spec (ht z i),flag]
  · intro j hj
    simp [Bool.eq_false_iff.mpr (Nat.find_min (ht z i) hj),flag]

theorem takeSome {f : Z → α × ℕ → Option ℕ} (hf : Uniform Y f)
    (ht : ∀ z i, ∃ n v, f z (i,n) = some v) :
    ∃ g : Z → α → ℕ, Uniform Y g ∧ ∀ z i, ∃ n, f z (i,n) = some (g z i) := by
  have h (z i) : ∃ n, (f z (i,n)).isSome = true :=
    let ⟨n,hn⟩ := ht z i
    ⟨n,Option.isSome_iff_exists.mpr hn⟩
  have hm := (hf.map Primrec.option_isSome).least h
  have hs := hf.comp ((Uniform.pure Primrec.id).pair hm)
  refine ⟨_,hs.map (Primrec.option_getD.comp .id (.const 0)),fun z i => ?_⟩
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (Nat.find_spec (h z i))
  exact ⟨Nat.find (h z i),by simp [hv]⟩

end IUA42.Uniform
