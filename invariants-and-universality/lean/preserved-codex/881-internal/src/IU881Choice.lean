import IU881Index
/-! Internal enumeration of all possible outputs of h on a single
lower cone. The only simultaneous choice is proved by the number game
on a countable sequence of nonempty Turing degrees. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i : Γ → N M}


def challenge (M : Model.{u}) (Y t : M.obj) :=
  ∃ f g, t = M.ordered f g ∧ Graph (val M f) f ∧ Graph (val M g) g ∧
    degree (tape (val M g)) ≠ read M Y (val M f 0).v

theorem challenge_game (Y : M.obj) :
    ∃ W, (∀ t, M.mem t W → ∃ p q, pairPlay (M:=M) p q t) ∧
      ∀ p q : Fn M, Inside p → Inside q →
        ((∃ t, pairPlay p q t ∧ M.mem t W) ↔ degree (tape q) ≠ read M Y (p 0).v) := by
  let C := M.power (M.power (M.power M.omega))
  have d : D (base M) (challenge M Y) := by
    unfold challenge
    apply D.ex; apply D.ex; apply D.and; · fo
    apply D.and; · fg
    apply D.and; · fg
    apply D.notEq; apply V.eq
    · exact V.degree (FnV.rd (V.last _)).tape
    · fo
  obtain ⟨W,h⟩ := sep (cross M C C) d
  refine ⟨W,fun t ht => ?_,fun p q hp hq => ⟨?_,?_⟩⟩
  · obtain ⟨f,g,e,a,b,_⟩ := ((h _).mp ht).2
    exact ⟨_,_,f,g,a,b,e⟩
  · rintro ⟨_,⟨f,g,hf,hg,rfl⟩,e⟩
    obtain ⟨_,_,k,_,_,l⟩ := ((h _).mp e).2
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) k
    rwa [hf.fun_eq,hg.fun_eq] at l
  · intro ne
    obtain ⟨f,hf⟩ := hp
    obtain ⟨g,hg⟩ := hq
    exact ⟨_,⟨_,_,hf,hg,rfl⟩,(h _).mpr ⟨in_cross (graph_bound hf) (graph_bound hg),
      f,g,rfl,by rwa [hf.fun_eq],by rwa [hg.fun_eq],by rwa [hf.fun_eq,hg.fun_eq]⟩⟩

private theorem play_first {s q : Fn M} (hs : Inside s) (hq : Inside q) :
    ∃ p : Fn M, Inside p ∧ p 0 = s (cp 0 0) ∧
      ∀ i, p i = s (cp i (history p q i)) := by
  let g := fun i h => cp h (cp (s (cp i h)) (q i))
  have hg : Step g := fun i h => h.cp (((FnV.fixed hs).call (i.cp h)).cp ((FnV.fixed hq).call i))
  let a := iter 0 g
  have ha : Inside a := graph_exists (Num.iter (s:=fun _ => g) (Num.const _)
    (Num.norm (V.root M)) (hg (Num.norm (V.last _).up) (Num.norm (V.last _))))
  let p := fun i => s (cp i (a i))
  have hp : Inside p := graph_exists ((FnV.fixed hs).call
    ((Num.norm (V.root _)).cp ((FnV.fixed ha).call (Num.norm (V.root _)))))
  have z : a 0 = 0 := iter_zero _ hg
  refine ⟨p,hp,by unfold p; rw [z],fun i => ?_⟩
  rw [hist_calc hp hq ha z (iter_succ _ hg) i]

def replyAt (M : Model.{u}) (s : Fn M) (e : N M) :=
  let g := fun i h => cp h (cp e (s (cp (cp i h) e)))
  fun i => s (cp (cp i (iter 0 g i)) e)

theorem replyV {s : Fn M} (hs : Inside s) (v : Num A i) :
    FnV A fun a => replyAt M s (i a) := by
  unfold FnV replyAt
  obtain ⟨f,rfl⟩ := hs.repr
  fx

private theorem play_second {s : Fn M} (hs : Inside s) (e : N M) :
    Inside (fun _ => e) ∧ Inside (replyAt M s e) ∧
      ∀ i, replyAt M s e i = s (cp (cp i (history (fun _ => e) (replyAt M s e) i)) e) := by
  let g := fun i h => cp h (cp e (s (cp (cp i h) e)))
  have hg : Step g := fun i h => h.cp ((Num.const e).cp
    ((FnV.fixed hs).call ((i.cp h).cp (Num.const e))))
  have ha : Inside (iter 0 g) := graph_exists (Num.iter (s:=fun _ => g) (Num.const _)
    (Num.norm (V.root M)) (hg (Num.norm (V.last _).up) (Num.norm (V.last _))))
  have hp : Inside (fun _ => e) := graph_exists (Num.const _)
  have hq := (replyV (A:=base M) hs (Num.const e)).internal M.empty
  refine ⟨hp,hq,fun i => ?_⟩
  rw [hist_calc hp hq ha (iter_zero _ hg) (iter_succ _ hg) i]
  rfl

theorem choose_degrees (ad : AD M) (Y : M.obj)
    (hy : ∀ e : N M, M.mem (read M Y e.v) (degrees M)) :
    ∃ G, ∀ e : N M, degree (view M (read M G e.v)) = read M Y e.v := by
  obtain ⟨W,u,v⟩ := challenge_game Y
  rcases ad W u with ⟨s,hs,w⟩|⟨s,hs,w⟩
  · obtain ⟨x,hx⟩ := (mem_degrees _).mp (hy (s (cp 0 0)))
    obtain ⟨p,hp,p0,h⟩ := play_first hs (bitIn x)
    have a := (v _ _ hp (bitIn x)).mp ((w _ _ hp (bitIn x)
      (by simpa only [ite_true] using h)).mpr trivial)
    rw [p0,hx] at a
    exact (a (congrArg degree (view_eq x))).elim
  · let f := fun t => (tape (replyAt M s (asN M t))).v
    have d : V (base M) f := (replyV hs (Num.norm (V.root M))).tape.v
    refine ⟨graphOn M M.omega f,fun e => ?_⟩
    rw [rd_graph d e.ok]
    unfold f
    rw [asN_v,view_eq]
    obtain ⟨hp,hq,h⟩ := play_second hs e
    exact Classical.byContradiction fun ne => (w _ _ hp hq
      (by simpa only [ite_false] using h)).mp ((v _ _ hp hq).mpr ne)

theorem below_list (ad : AD M) {h : M.obj}
    (hh : Maps M (degrees M) (degrees M) h) (y : Real M) :
    ∃ L, ∀ t, below M t (degree y) → ∀ r : Real M, below M (degree r) (read M h t) →
      ∃ e : N M, read M L e.v = r.v := by
  let f := fun k => read M h (degree (downReal M y (asN M k)))
  have df : V (base M) f := (V.const _).rd (V.degree (downV (RV.const _) (Num.norm (V.root _))))
  obtain ⟨G,hG⟩ := choose_degrees ad (graphOn M M.omega f)
    (fun e => by rw [rd_graph df e.ok]; exact hh.2 _ (in_degrees _))
  let g := fun k => (downReal M
    (view M (read M G (lo (asN M k)).v)) (hi (asN M k))).v
  have dg : V (base M) g := (downV (RV.view ((V.const _).rd (Num.norm (V.root _)).lo.v))
    (Num.norm (V.root _)).hi).v
  refine ⟨graphOn M M.omega g,fun t ht r hr => ?_⟩
  obtain ⟨x,_,rfl,_,_⟩ := show below M t (degree y) from ht
  obtain ⟨i,hi'⟩ := down_surj ((below_deg _ _).mp ht)
  have e := hG i
  rw [rd_graph df i.ok] at e
  unfold f at e
  rw [asN_v,hi'] at e
  rw [← e,below_deg] at hr
  obtain ⟨j,hj⟩ := down_surj hr
  refine ⟨cp i j,?_⟩
  rw [rd_graph dg (cp i j).ok]
  unfold g
  rw [asN_v,lo_cp,hi_cp,hj]
end IU881
