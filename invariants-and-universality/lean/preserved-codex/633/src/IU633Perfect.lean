import IU633Winner
open IU16410 IU823FO IU823FO.Machine Classical
noncomputable section
namespace IU633FO.PerfectGame
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {X : M.obj} {s p q : Fn M} {x y r t : Real M}
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500

def answer (s : Fn M) (n h w : N M) := s (cp (cp n h) w)
def works (s : Fn M) (y : Real M) (n h w : N M) :=
  n ≤ lo w ∧ Begins w y ∧ bit y (lo w) = bool (answer s n h w)

theorem worksDef {r : Γ → Real M} {i j k : Γ → N M} (hs : Inside s)
    (v : RV C r) (a : Num C i) (b : Num C j) (c : Num C k) :
    D C (fun z => works s (r z) (i z) (j z) (k z)) := by
  unfold works Begins answer
  apply D.and (a.le c.lo)
  apply D.and
  · apply D.allN
    have l := Num.norm (V.last C)
    exact (l.lt c.lo.up).imp ((v.up.bit.call l).eq (c.up.look l))
  exact (v.bit.call c.lo).eq ((FnV.fixed hs).call ((a.cp b).cp c)).bool

theorem halt (hs : Inside s) (hy : M.mem y.v X)
    (u : ∀ p q : Fn M, Inside p → Inside q →
    (∀ n, q n = answer s n (history p q n) (p n)) → ¬ payoff X p q) :
    ∃ n h, ¬ ∃ w, works s y n h w := by
  apply Classical.byContradiction
  intro no
  let a := fun n h => pick 0 (Smallest (works s y n h))
  let b := fun n h => answer s n h (a n h)
  have ok (n h) : works s y n h (a n h) := by
    obtain ⟨w,hw⟩ := least (P:=works s y n h)
      (worksDef hs (RV.const _) (Num.const _) (Num.const _) (Num.norm (V.root _)))
      (Classical.byContradiction fun e => no ⟨n,h,e⟩)
    unfold a; rw [pick_spec hw (fun _ t => t.eq hw)]; exact hw.1
  have ad : Step a := by
    intro Δ B i j d e
    unfold a; apply Num.pick
    unfold Smallest
    repeat' first | with_reducible apply worksDef hs (RV.const y) | fo1
  have bd : Step b := fun d e => (FnV.fixed hs).call ((d.cp e).cp (ad d e))
  obtain ⟨l,r,il,ir,a'⟩ := run (a:=a) (b:=b) ad bd
  apply u l r il ir
  · intro i; rw [(a' i).1,(a' i).2]
  · refine ⟨y,hy,fun i => ?_⟩
    rw [(a' i).1,(a' i).2]
    exact ok i _

def stuck (s : Fn M) (y : Real M) (z : N M) :=
  lo (hi z) = lo (lo z) ∧ Begins (hi z) y ∧ ¬ ∃ w, works s y (lo (lo z)) (hi (lo z)) w
theorem stuckDef {r : Γ → Real M} {i : Γ → N M} (hs : Inside s)
    (v : RV C r) (a : Num C i) : D C (fun t => stuck s (r t) (i t)) := by
  unfold stuck Begins
  apply D.and; · fw
  apply D.and
  · apply D.allN
    have l := Num.norm (V.last C)
    exact (l.lt a.hi.lo.up).imp ((v.up.bit.call l).eq (a.hi.up.look l))
  apply D.neg; apply D.exN
  exact worksDef hs v.up a.lo.lo.up a.lo.hi.up (Num.norm (V.last _))

theorem stuck_unique {z : N M} (l : stuck s x z) (r : stuck s y z) : x = y := by
  apply Real.by_bit
  intro j
  apply Classical.byContradiction
  intro h
  obtain ⟨i,ne,prev⟩ := least (P:=fun i => bit x i ≠ bit y i)
    (D.notEq (((FnV.fixed (bitIn x)).call (Num.norm (V.root M))).eq
      ((FnV.fixed (bitIn y)).call (Num.norm (V.root M))))) ⟨j,h⟩
  have le : lo (lo z) ≤ i := by
    rw [← l.1]
    exact (total _ _).resolve_right fun u => ne ((l.2.1 i u).trans (r.2.1 i u).symm)
  let v := tab i (bit x)
  have a : Begins v x := by
    intro k hk; rw [lo_tab] at hk; exact (look_tab (bitIn x) hk).symm
  have b : Begins v y := by
    intro k hk
    have t : k < i := by simpa only [v,lo_tab] using hk
    exact (Classical.byContradiction (prev k t)).symm.trans (a _ hk)
  have g : lo (lo z) ≤ lo v := by rw [lo_tab]; exact le
  let c := bool (answer s (lo (lo z)) (hi (lo z)) v)
  have u : bit x i ≠ c := fun e => l.2.2 ⟨v,g,a,by rw [lo_tab]; exact e⟩
  have w : bit y i ≠ c := fun e => r.2.2 ⟨v,g,b,by rw [lo_tab]; exact e⟩
  unfold c IU823FO.bool at u w
  unfold bit at ne u w
  split at ne <;> rename_i k <;> split at ne <;> rename_i m <;>
    simp only [k,m,ite_true,ite_false] at u w <;> split at u <;> rename_i e <;>
      simp only [e,ite_true,ite_false] at w <;> first | exact ne rfl | exact u rfl | exact w rfl

theorem secondWins (sub : M.sub X (reals M)) (h : Forced (M:=M) X False) :
    (model M).count M.omega X := by
  obtain ⟨s,hs,k⟩ := h
  let key z := pick 0 (Smallest (stuck s (view M z)))
  have d : V (base M) (fun z => (key z).v) := by
    apply Num.v
    unfold key; apply Num.pick; unfold Smallest
    repeat' first | with_reducible apply stuckDef hs | with_reducible apply RV.view | fo1
  have eq {z} (hz : M.mem z X) : (view M z).v = z :=
    congrArg Real.v (view_eq (M:=M) ⟨_,(M.power_spec _ _).mp (sub _ hz)⟩)
  have ok {z} (hz : M.mem z X) : stuck s (view M z) (key z) := by
    obtain ⟨n,i,l⟩ := halt (y:=view M z) hs (by rw [eq hz]; exact hz)
      (fun p q ip iq e => (k p q ip iq (fun j => by rw [ite_false]; exact e j)).mp)
    let w := tab n (bit (view M z))
    have t : stuck s (view M z) (cp (cp n i) w) := by
      unfold stuck; simp only [w,lo_cp,hi_cp,lo_tab]
      exact ⟨trivial,fun j hj => by rw [lo_tab] at hj; exact (look_tab (bitIn _) hj).symm,l⟩
    obtain ⟨u,v⟩ := least (P:=stuck s (view M z))
      (stuckDef hs (RV.const _) (Num.norm (V.root _))) ⟨_,t⟩
    unfold key; rw [pick_spec v (fun _ a => a.eq v)]; exact v.1
  obtain ⟨f,hf,_⟩ := formEmb (X:=X) (Y:=M.omega) d (fun _ _ => N.ok _) (by
    intro u v a b e
    have t := ok a; rw [N.ext e] at t
    exact (eq a).symm.trans ((congrArg Real.v (stuck_unique t (ok b))).trans (eq b)))
  exact ⟨f,hf⟩

theorem perfectSet (ad : AD M) : PSP M := by
  intro X sub n
  rcases decideGame ad X with w|w
  · exact firstWins w
  · exact (n (secondWins sub w)).elim
end IU633FO.PerfectGame
