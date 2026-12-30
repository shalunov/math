import FirstJump.Minima.Internal.Approximation
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
open Classical Computes RR.Internal
set_option maxHeartbeats 3400000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {o a b c d f : Fn M}
variable {x y z r m U V W : Real M} {i j k n t s w : N M}

open RR.Internal.Cubical

/-- Uniform semidecision of the lower cut of every finite prefix. -/
theorem Approx.lower (p : Approx y m U f) (i k : N M) :
    k < rank m i ↔ ∃ s, i ≤ s ∧ k < rank (sample (f s)) i := by
  constructor
  · intro t
    obtain ⟨b,e,v⟩ := p.stable i
    exact ⟨b,e,by rwa [← rank_agree (v _ (refl _))]⟩
  rintro ⟨s,h,t⟩
  exact tll t (rank_before h ((p.best s).le (fun v => p.inside (stage_open _ v))))

theorem Approx.jumpCheck (p : Approx y m U f) :
    Check (bit (jump y)) (fun v => hi v < rank m (lo v)) := by
  have d : Check (bit y) (fun t => lo (lo t) ≤ hi t ∧
      hi (lo t) < rank (sample (f (hi t))) (lo (lo t))) :=
    (Check.le ident.left.left ident.right).both
      (Check.lt ident.left.right (rankPC (p.program.ap ident.right) ident.left.left))
  exact (jump_query (P:=fun v s => lo v ≤ s ∧ hi v < rank (sample (f s)) (lo v)) d).congr
    fun _ => (p.lower _ _).symm

theorem RandomMinimum.le_jump (h : RandomMinimum y m) : TLe m (IU8114.jump y) := by
  obtain ⟨U,f,p⟩ := h.approx
  apply rank_read
  apply Computes.search p.jumpCheck.neg
  intro i
  simp only [lo_cp,hi_cp,zero_test,ne_eq,not_not]
  exact ⟨ir _,fun _ t => t⟩

/-- On input k, search for a stage when the first k+2 bits agree. -/
theorem Approx.findStage (p : Approx y m U f) :
    ∃ t : Fn M, Computes (bit (join y m)) t ∧
      ∀ k, S (S k) ≤ t k ∧ Agree m (sample (f (t k))) (S (S k)) := by
  let P := fun k s => S (S k) ≤ s ∧ Agree m (sample (f s)) (S (S k))
  have d : Check (bit (join y m)) (fun i => P (lo i) (hi i)) := by
    have v := Computes.trans (join_l y m) p.program
    have u := Computes.trans (join_r y m) (rank_self m)
    apply (Check.le ident.left.succ.succ ident.right).both
    exact (Check.eq (u.ap ident.left.succ.succ)
      (rankPC (v.ap ident.right) ident.left.succ.succ)).congr
        fun _ => ⟨rank_eq_agree,rank_agree⟩
  apply choose_check (P:=P) d
  intro k
  obtain ⟨b,h,t⟩ := p.stable (S (S k))
  exact ⟨b,h,t _ (refl _)⟩

/-- The monograph's prediction theorem uses the *first* internal halting
time. A prediction after the prefix has settled would catch the target. -/
theorem RandomMinimum.jump_le (h : RandomMinimum y m) : TLe (IU8114.jump y) (join y m) := by
  obtain ⟨U,f,p⟩ := h.approx
  obtain ⟨t,d,e⟩ := p.findStage
  obtain ⟨j,g⟩ := prediction (samplePC (p.program.ap ident.left) ident.right) h.1
  have z (k : N M) (l : j ≤ k) : Found y k (t k) ↔ Halts y k := by
    constructor
    · rintro ⟨s,_,a⟩
      exact ⟨s,a⟩
    intro a
    obtain ⟨s,q⟩ := fresh a
    refine ⟨s,(split_lt _ _).resolve_right ?_,q.1⟩
    intro w
    have c := p.persistence (e k).1 (e k).2 w
    apply g k s l q
    intro i b
    simp only [lo_cp,hi_cp]
    exact (c i b).symm
  apply read_tape
  let b := tab j (bit (jump y))
  have r : Check (bit (join y m)) (fun k => Found y k (t k)) := by
    have u : Check (bit y) (fun i => Found y (lo i) (hi i)) :=
      foundPC ident.left ident.right
    simpa only [lo_cp,hi_cp] using
      (show Check (bit (join y m)) (fun i => Found y (lo i) (hi i)) from
        Computes.trans (join_l y m) u).pre (ident.pair d)
  apply (Finite.selectPC (Check.lt ident (kon j))
    (Check.eq ((kon b).look ident) (kon 1)) r).congr
  intro i
  by_cases l : i < j
  · simp only [l,ite_true,b,look_tab (bitIn _) l]
  simp only [l,ite_false,z _ ((total j i).resolve_right l),jump_spec]

theorem RandomMinimum.jump (h : RandomMinimum y m) :
    degree (join y m) = degree (IU8114.jump y) :=
  (degree_eq _ _).mpr ⟨join_le (IU8114.le_jump _) h.le_jump,h.jump_le⟩

end FirstJump.Minima.Internal
