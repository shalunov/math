/-
A uniformity check for the finite-choice computation. The same finite
algorithm must work throughout an indexed family of oracle problems.
A separate index for each member of the family would not suffice here.
-/
import IU42Duel

set_option autoImplicit false
noncomputable section
namespace IUA42

variable {Z α β δ : Type} [Primcodable α] [Primcodable β] [Primcodable δ]

structure Observes {B : Type} (v : B) (a : ℕ → Option B) : Prop where
  sound : ∀ {k w}, a k = some w → w = v
  full : Late fun k => a k = some v

theorem Observes.pure {B : Type} (v : B) : Observes v (fun _ => some v) :=
  ⟨fun h => (Option.some.inj h).symm,Late.always fun _ => rfl⟩

theorem Observes.bind {A B : Type} {v : A} {u : B} {a : ℕ → Option A} {b : A → ℕ → Option B}
    (ha : Observes v a) (hb : Observes u (b v)) :
    Observes u fun k => (a k).bind fun w => b w k := by
  constructor
  · intro k w hw
    obtain ⟨v',h₁,h₂⟩ := Option.bind_eq_some_iff.mp hw
    rw [ha.sound h₁] at h₂
    exact hb.sound h₂
  · exact (ha.full.and hb.full).mono fun _ h => Option.bind_eq_some_iff.mpr ⟨v,h.1,h.2⟩

theorem Observes.ofTracks {v : ℕ} {p : Part ℕ} {a : ℕ → Option ℕ} (h : Tracks p a) (hv : v ∈ p) :
    Observes v a :=
  ⟨fun he => Part.mem_unique (h.sound he) hv,h.full hv⟩

/-- One primitive approximator works for all z, without receiving z. -/
def Uniform (Y : Z → Tape) (f : Z → α → β) : Prop :=
  ∃ a : α × List ℕ → Option β, Primrec a ∧
    ∀ z i, Observes (f z i) fun k => a (i,pref (Y z) k)

namespace Uniform
variable {Y : Z → Tape}

theorem pure {f : α → β} (hf : Primrec f) : Uniform Y fun _ => f :=
  ⟨_,Primrec.option_some.comp (hf.comp .fst),fun _ _ => Observes.pure _⟩

theorem comp {f : Z → β → δ} {g : Z → α → β} (hf : Uniform Y f) (hg : Uniform Y g) :
    Uniform Y fun z x => f z (g z x) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  refine ⟨_,hb.option_bind (ha.comp (Primrec.snd.pair (Primrec.snd.comp .fst))).to₂,?_⟩
  exact fun z i => (hg z i).bind (b := fun j k => a (j,pref (Y z) k)) (hf z _)

theorem map {f : Z → α → β} {g : β → δ} (hf : Uniform Y f) (hg : Primrec g) :
    Uniform Y fun z x => g (f z x) :=
  (pure hg).comp hf

theorem pre {f : Z → β → δ} {g : α → β} (hf : Uniform Y f) (hg : Primrec g) :
    Uniform Y fun z x => f z (g x) :=
  hf.comp (pure hg)

theorem pair {f : Z → α → β} {g : Z → α → δ} (hf : Uniform Y f) (hg : Uniform Y g) :
    Uniform Y fun z x => (f z x,g z x) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  let t := fun q : α × List ℕ => (a q).bind fun u => (b q).bind fun v => some (u,v)
  have ht : Primrec t := ha.option_bind ((hb.comp .fst).option_bind
    (Primrec.option_some.comp ((Primrec.snd.comp .fst).pair .snd)).to₂).to₂
  refine ⟨t,ht,fun z i => ?_⟩
  exact (hf z i).bind (b := fun u k => (b (i,pref (Y z) k)).bind fun v => some (u,v))
    ((hg z i).bind (b := fun v _ => some (f z i,v)) (Observes.pure _))

theorem select {p : Z → α → Bool} {f g : Z → α → β} (hp : Uniform Y p)
    (hf : Uniform Y f) (hg : Uniform Y g) :
    Uniform Y fun z x => bif p z x then f z x else g z x :=
  (hp.pair (hf.pair hg)).map (Primrec.cond .fst (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))

theorem congr {f g : Z → α → β} (hf : Uniform Y f) (h : ∀ z i, f z i = g z i) :
    Uniform Y g :=
  (show f = g from funext fun z => funext fun i => h z i) ▸ hf

theorem tape : Uniform Y Y := by
  have h : Uniform Y fun z i => (Y z i).toNat :=
    ⟨_,Primrec.list_getElem?.comp .snd .fst,fun z i =>
      Observes.ofTracks (track_get (Y z) i) (Part.mem_some_iff.mpr rfl)⟩
  exact (h.map (Primrec.beq.comp .id (.const 1))).congr fun z i => by cases Y z i <;> rfl

theorem transfer {X : Z → Tape} {e : ℕ} {f : Z → α → β}
    (hf : Uniform X f) (he : ∀ z, Reads (Y z) e (X z)) : Uniform Y f := by
  obtain ⟨a,ha,hf⟩ := hf
  refine ⟨_,ha.comp (Primrec.fst.pair (sub_comp (.const e) (.const 0) .snd)),fun z i => ?_⟩
  have h : Serves (Y z) e 0 (X z) := he z
  constructor
  · intro k v hv
    dsimp only at hv
    rw [h.sub_eq] at hv
    exact (hf z i).sound hv
  · obtain ⟨b,hb⟩ := (hf z i).full
    exact (h.long b).mono fun k hk => by dsimp only; rw [h.sub_eq]; exact hb _ hk

theorem lower_index : ∃ e, ∀ y, Reads (J y) e y := by
  have ha : Primrec fun q : ℕ × ℕ × List ℕ => q.2.2[probe testOne_pr q.2.1]? :=
    Primrec.list_getElem?.comp (Primrec.snd.comp .snd) ((probe_pr testOne_pr).comp (Primrec.fst.comp .snd))
  refine ⟨Nat.pair (fixed ha) 0,fun y i => ?_⟩
  have h := track_get (J y) (probe testOne_pr i)
  have he : (y i).toNat ∈ oracle (J y) (probe testOne_pr i) := by simp [oracle,bitJ]
  exact (fixed_ok ha).answer (fun _ _ hu => Part.mem_unique (h.sound hu) he) (h.full he).get

theorem jump {f : Z → α → β} (hf : Uniform Y f) : Uniform (J ∘ Y) f :=
  let ⟨_,he⟩ := lower_index
  hf.transfer fun z => he (Y z)

theorem evaluated {f : Z → ℕ → ℕ} {e : ℕ}
    (h : ∀ z n, f z n ∈ phi (Y z) e n) : Uniform Y f :=
  ⟨_,sim_comp (.const e) .fst .snd,fun z n => Observes.ofTracks (sim_tracks _ _ _) (h z n)⟩

theorem machine {f : Z → α → ℕ} (hf : Uniform Y f) :
    ∃ e, ∀ z i, phi (Y z) e (Encodable.encode i) = Part.some (f z i) := by
  obtain ⟨a,ha,hf⟩ := hf
  let b : Test := fun q => (Encodable.decode q.2.1).bind fun i => a (i,q.2.2)
  have hb : Primrec b :=
    (Primrec.decode.comp (Primrec.fst.comp .snd)).option_bind
      (ha.comp (Primrec.snd.pair (Primrec.snd.comp (Primrec.snd.comp .fst)))).to₂
  obtain ⟨c,hc⟩ := compiler hb
  refine ⟨Nat.pair c 0,fun z i => Part.eq_some_iff.mpr (hc.answer ?_ ?_)⟩
  · intro k u hu
    simp only [b,Encodable.encodek,Option.bind_some] at hu
    exact (hf z i).sound hu
  · simpa only [b,Encodable.encodek,Option.bind_some] using (hf z i).full.get

end Uniform
end IUA42
