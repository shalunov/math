import IU881Disintegrate
/-! The internal fair predicate is proper. No consistency or standard
omega hypothesis is needed to obtain a tape from a full set. -/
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


theorem avoids_level (b : budget M O (S 0)) (n : N M) :
    ∃ w, M.sub w n.v ∧ ¬ seen M O w n := by
  rcases casesN n with rfl|⟨m,rfl⟩
  · exact ⟨M.empty,fun _ h => (M.empty_spec _ h).elim,seen_bottom b _⟩
  apply Classical.byContradiction; intro no
  have all (w) (s : M.sub w (S m).v) : seen M O w (S m) :=
    Classical.byContradiction fun e => no ⟨w,s,e⟩
  obtain ⟨f,h,g⟩ := b m
  rw [sp,comm 0,p0] at h g
  have e : inj M (words (S m)) (words (S m)) f :=
    ⟨fun w hw => (in_words _ _).mpr (lift_sub (h _ (all w ((in_words _ _).mp hw)))),
      fun _ _ u v => g _ _ (all _ ((in_words _ _).mp u)) (all _ ((in_words _ _).mp v))⟩
  have a : M.sub M.empty m.v := fun _ t => (M.empty_spec _ t).elim
  obtain ⟨w,hw,t⟩ := full _ _ (fun _ z => z) _ e _
    ((in_words _ _).mpr (tag_sub a))
  exact tag_ne (h _ (all w ((in_words _ _).mp hw))) t.symm

theorem proper (M : Model.{u}) : ¬ Fair M (fun _ => False) := by
  intro bad
  obtain ⟨O,b,c⟩ := bad (S 0)
  have f (n : N M) : ∃ w, Shift.front M.empty O M.empty n w := by
    obtain ⟨w,s,t⟩ := avoids_level b n
    exact ⟨w,s,fun _ _ _ _ e => (M.empty_spec _ e).elim,t⟩
  let x : Real M := ⟨path M M.empty O M.empty,fun _ h => ((path_mem _ _ _ _ _).mp h).1⟩
  obtain ⟨n,h⟩ := c x id
  obtain ⟨l,u,w,g,s⟩ := path_live f n n
  exact g.2.2 ⟨g.1,n,u,s.rev.carry h⟩

theorem realize {p : Real M → Prop} (h : Fair M p) : ∃ x, p x :=
  Classical.byContradiction fun e => proper M (h.mono (fun z hz => e ⟨z,hz⟩))

theorem row_sections (ad : AD M) (ha : lists M I a) (hn : M.mem n.v I)
    (H : M.obj) {p : M.obj → M.obj → Prop}
    (d : ∀ {Γ : Type u} {A : Ctx M Γ} {x y : Γ → M.obj},
      V A x → V A y → D A (fun z => p (x z) (y z)))
    (h : Fair M fun z => p (read M (vector M I a z) n.v) (value M I a H z)) :
    Fair M fun x => Fair M fun y => p (entry M a n.v y) (rowOutput I a H n x y) := by
  apply sections ad _ ((joint_row_law ha hn H p).mpr h)
  exact fun u v => d (V.degree (joinV (RV.const _) v)) (rowOutputV I a H n u v)

theorem rows_joint (p : Real M → Real M → Prop) :
    (Fair M fun z => p (row M z 0) (row M z 1)) ↔ joint p := by
  let r := fun (k l : N M) => (∃ t, k = cp 0 t ∧ l = ev t) ∨ (∃ t, k = cp 1 t ∧ l = S (ev t))
  have d : D (base M).up.up (fun a => r (asN M a.1.2) (asN M a.2)) := by unfold r ev; fd
  have u : partialBij M (wiring M r) := by
    unfold partialBij; simp only [wiring_edge d,r]
    constructor
    · rintro _ _ _ (⟨t,rfl,rfl⟩|⟨t,rfl,rfl⟩) (⟨v,a,rfl⟩|⟨v,a,rfl⟩)
      · rw [(cp_inj a).2]
      · exact (nz (cp_inj a).1.symm).elim
      · exact (nz (cp_inj a).1).elim
      · rw [(cp_inj a).2]
    · rintro _ _ _ (⟨t,rfl,rfl⟩|⟨t,rfl,rfl⟩) (⟨v,rfl,a⟩|⟨v,rfl,a⟩)
      · rw [ev_inj a]
      · exact (ev_ne_odd _ _ a).elim
      · exact (ev_ne_odd _ _ a.symm).elim
      · rw [odd_inj a]
  apply fair_transport u; intro x y e
  have a : row M x 0 = frontTape y := by
    apply Real.by_mem; intro t
    rw [row_spec,is_bit,is_bit,frontTape,select_bit (ev_in _),← is_bit,← is_bit]
    exact e _ _ ((wiring_edge d _ _).mpr (.inl ⟨_,rfl,rfl⟩))
  have b : row M x 1 = backTape y := by
    apply Real.by_mem; intro t
    rw [row_spec,is_bit,is_bit,backTape,select_bit (odd_in _),← is_bit,← is_bit]
    exact e _ _ ((wiring_edge d _ _).mpr (.inr ⟨_,rfl,rfl⟩))
  rw [a,b]
end IU881.Freeze
