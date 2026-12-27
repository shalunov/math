import LabelSet1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

def Rule (M : ZFCModel.{0}) (R a x y z : M.obj) :=
  ∃ t u, t = M.ordered x y ∧ u = M.ordered a t ∧ M.atPair R u z

structure System (M : ZFCModel.{0}) (A P R : M.obj) : Prop where
  unique : ∀ a x y z w, Rule M R a x y z → Rule M R a x y w → z = w
  keep : ∀ x, M.mem x A → ∃ a, M.mem a P ∧ Rule M R a x x x

def NextSet (M : ZFCModel.{0}) (A P R B C : M.obj) :=
  ∀ z, M.mem z C ↔ M.mem z A ∧ ∃ a x y, M.mem a P ∧ M.mem x B ∧ M.mem y B ∧ Rule M R a x y z

variable {A P R B C : M.obj}

theorem next_map (M : ZFCModel.{0}) (A P R : M.obj) :
    ∃ f, M.Map f (M.power A) (M.power A) ∧
      ∀ B, M.mem B (M.power A) → NextSet M A P R B (M.app f B) := by
  obtain ⟨r,h⟩ := M.relate (M.power A) (M.power A) (push A (push P (M.env R)))
    (fun s => NextSet M (s 2) (s 3) (s 4) (s 0) (s 1))
    (by unfold NextSet Rule; sets16410)
  change M.Rel _ _ r (NextSet M A P R) at h
  apply ZFCModel.select h
  intro D _
  obtain ⟨E,e⟩ := M.cut A (push P (push D (M.env R)))
    (fun s => ∃ a x y, M.mem a (s 1) ∧ M.mem x (s 2) ∧ M.mem y (s 2) ∧
      Rule M (s 3) a x y (s 0)) (by unfold Rule; sets16410)
  exact ⟨E,(M.laws.power_spec _ _).mpr (fun _ q => ((e _).mp q).1),e⟩

theorem NextSet.grows (n : NextSet M A P R B C) (r : System M A P R) (s : M.sub B A) :
    M.sub B C := by
  intro x hx
  obtain ⟨a,ha,e⟩ := r.keep x (s _ hx)
  exact (n _).mpr ⟨s _ hx,a,x,x,ha,hx,hx,e⟩

theorem NextSet.bound (n : NextSet M A P R B C) (r : System M A P R)
    (hk : M.InfiniteCard k) (hp : M.AtMost P k) (hb : M.AtMost B k) :
    M.AtMost C k := by
  obtain ⟨D,d⟩ := M.cartesian B B
  obtain ⟨E,e⟩ := M.cartesian P D
  obtain ⟨T,t⟩ := M.relate C E (M.env R)
    (fun s => ∃ a x y v, v = M.ordered x y ∧ s 1 = M.ordered a v ∧ Rule M (s 2) a x y (s 0))
    (by unfold Rule; sets16410)
  change M.Rel C E T (fun z u => ∃ a x y v, v = M.ordered x y ∧ u = M.ordered a v ∧
    Rule M R a x y z) at t
  refine ZFCModel.trans (disjoint_codes t ?_ ?_) (prod_size hk e hp (prod_size hk d hb hb))
  · intro z hz
    obtain ⟨a,x,y,ha,hx,hy,b⟩ := ((n _).mp hz).2
    exact ⟨_,prod_hit e ha (prod_hit d hx hy),a,x,y,_,rfl,rfl,b⟩
  · rintro z w _ _ _ _ ⟨a,x,y,_,rfl,rfl,b⟩ ⟨c,v,u,_,rfl,j,l⟩
    obtain ⟨rfl,h⟩ := ordered_inj j
    obtain ⟨rfl,rfl⟩ := ordered_inj h
    exact r.unique _ _ _ _ _ b l

theorem System.tower (r : System M A P R) (hk : M.InfiniteCard k)
    (hp : M.AtMost P k) (hb : M.AtMost B k) (s : M.sub B A) :
    ∃ u, M.Map u M.omega (M.power A) ∧ M.app u M.empty = B ∧
    ∀ n, M.mem n M.omega → M.AtMost (M.app u n) k ∧
      NextSet M A P R (M.app u n) (M.app u (M.succ n)) := by
  obtain ⟨f,m,w⟩ := next_map M A P R
  obtain ⟨u,v,run⟩ := M.iterate m ((M.laws.power_spec _ _).mpr s)
  have step (n) (hn : M.mem n M.omega) :
      NextSet M A P R (M.app u n) (M.app u (M.succ n)) := by
    rw [M.run_eval m v run n hn]
    exact w _ (v.2 _ hn).1
  have size : ∀ n, M.mem n M.omega → ∃ D, M.atPair u n D ∧ M.AtMost D k := by
    refine M.induct (push u (M.env k)) (fun a => ∃ D, M.atPair (a 1) (a 0) D ∧
      M.AtMost D (a 2)) (by sets16410) ⟨B,run.1,hb⟩ ?_
    rintro n hn ⟨D,e,j⟩
    change M.atPair u n D at e
    rw [← map_at v e] at j
    exact ⟨_,(v.2 _ (M.laws.infinity.1.2 _ hn)).2,(step _ hn).bound r hk hp j⟩
  refine ⟨u,v,map_at v run.1,fun n hn => ⟨?_,step _ hn⟩⟩
  obtain ⟨D,p,hD⟩ := size _ hn
  rw [map_at v p]
  exact hD

end IU1796.History
