import RankViews1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {n E Y L J Z F : M.obj}

theorem Expanded.ranked (a : Expanded M n E Y L J Z F)
    (h : Ranked M M.K M.omegaOne n E) (d : Copies M E Y L J) (q : Dominates M E Y) :
    Ranked M M.K M.omegaOne (M.succ n) Z := by
  refine ⟨a.small,?_,?_,?_⟩
  · intro w hw
    obtain ⟨e,y,he,hy,rfl⟩ := (a.range _).mp hw
    obtain ⟨r,b,rfl,_⟩ := h.2.1 _ he
    obtain ⟨t,c,eq,m,hc,_,_,l,x⟩ := a.read _ _ _ he hy
    have v : View M n E Y L J F t c r b y := ⟨he,hy,eq,m,hc,l,x⟩
    exact ⟨_,_,eq,⟨m,v.injective h d⟩,hc⟩
  · intro t c u v x z e e' p p' q q'
    obtain ⟨r,b,y,i⟩ := a.decode h e
    obtain ⟨s,l,w,j⟩ := a.decode h e'
    have same (r1 : r = s ∧ b = l) (r2 : y = w) : t = u ∧ c = v := by
      obtain ⟨rfl,rfl⟩ := r1
      subst w
      exact ordered_inj (i.value.symm.trans j.value)
    rcases i.shared j h d p p' with ⟨g,g'⟩|⟨g,x',o,t',eq⟩ <;>
      rcases i.shared j h d q q' with ⟨k,k'⟩|⟨k,z',m,u',eq'⟩
    · exact .inl (g'.trans k'.symm)
    · exact .inr (same g k)
    · exact .inr (same k g)
    rcases h.2.2.1 _ _ _ _ _ _ i.face j.face o t' m u' with rfl|b
    · exact .inl (eq.trans eq'.symm)
    exact .inr (same b g)
  intro f mf
  obtain ⟨g,mg,tg⟩ := precompose d.last mf
  obtain ⟨y,hy,s⟩ := q.2 _ mg
  obtain ⟨k,mk,tk⟩ := precompose (d.copy _ hy) mf
  obtain ⟨r,b,he,o⟩ := h.high mk
  obtain ⟨t,c,eq,mt,hc,bc,uc,l,x⟩ := a.read _ _ _ he hy
  refine ⟨t,c,(a.range _).mpr ⟨_,_,he,hy,eq⟩,?_⟩
  intro i z v iz zv
  rw [← map_at mf zv,← map_at mt iz]
  have climb {p b} (e : M.mem p b) (u : b = c ∨ M.mem b c) : M.mem p c :=
    u.elim (fun v => v ▸ e) (fun w => M.laws.omegaOne_spec.1.1.2.1 _ hc _ w _ e)
  rcases (M.mem_succ _ _).mp (pair_domain mt iz).1 with hi|rfl
  · rw [x _ hi,← tk _ ((h.row he).1.1.2 _ hi).1]
    exact climb (o _ hi) bc
  rw [l,← tg _ he]
  exact climb (s _ he) uc

theorem all_ranks (dom : Domination M) :
    ∀ n, M.mem n M.omega → ∃ E, Ranked M M.K M.omegaOne n E := by
  refine M.induct (push M.K (M.env M.omegaOne))
    (fun s => ∃ E, Ranked M (s 1) (s 2) (s 0) E)
    (by apply D.some; apply ranked_formula) (rank_zero M) ?_
  rintro n _ ⟨E,h⟩
  change Ranked M M.K M.omegaOne n E at h
  have v : Below M E := h.1
  obtain ⟨Y,w,q⟩ := dom E v
  obtain ⟨L,J,d⟩ := vertex_copies v.le w
  obtain ⟨Z,F,a⟩ := expansion h w q d
  exact ⟨Z,a.ranked h d q⟩

end IU1796.Lower
