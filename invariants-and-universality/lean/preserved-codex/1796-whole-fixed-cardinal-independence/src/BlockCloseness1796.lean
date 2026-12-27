import BudgetUnion1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {n S : M.obj}

theorem cannot_fit (hn : M.mem n M.omega) (z : M.mem M.empty n) (u : M.sub n S)
    (h : Fits M M.two n S) : False := by
  obtain ⟨P,p,b⟩ := h
  have t : M.AtMost (M.succ n) P := by
    obtain ⟨r,q⟩ := M.relate (M.succ n) P (push n (push M.empty (M.env M.one)))
      (fun s => s 1 = M.ordered (s 3) (s 0) ∨
        (s 0 = s 2 ∧ s 1 = M.ordered (s 4) (s 3))) (by sets16410)
    change M.Rel (M.succ n) P r (fun x y =>
      y = M.ordered M.empty x ∨ (x = n ∧ y = M.ordered M.one M.empty)) at q
    apply disjoint_codes q
    · intro x hx
      rcases (M.mem_succ _ _).mp hx with a|rfl
      · exact ⟨_,prod_hit p (empty_two M) (u _ a),.inl rfl⟩
      exact ⟨_,prod_hit p (one_two M) (u _ z),.inr ⟨rfl,rfl⟩⟩
    intro x y w _ _ _ a c
    rcases a with e|⟨e,g⟩ <;> rcases c with f|⟨f,l⟩
    · exact (ordered_inj (e.symm.trans f)).2
    · exact (succ_ne M _ (ordered_inj (l.symm.trans e)).1).elim
    · exact (succ_ne M _ (ordered_inj (g.symm.trans f)).1).elim
    exact e.trans f.symm
  exact smaller (M.finite_card (M.laws.infinity.1.2 _ hn))
    ((M.mem_succ _ _).mpr (.inr rfl)) (ZFCModel.trans t b)

def site (M : ZFCModel.{0}) (n v k : M.obj) := M.ordered n (M.ordered v k)

def AgreeAt (M : ZFCModel.{0}) (x y n v k : M.obj) :=
  ∀ s t a b, t = M.ordered v k → s = M.ordered n t →
    M.atPair x s a → M.atPair y s b → a = b

/-- No condition uses an externally finite sequence. Each unmarked
    row has at most one d-th of its coordinates available for differences. -/
def Close (M : ZFCModel.{0}) (ω K T U d x y : M.obj) :=
  (∀ n k v, M.mem n ω → M.mem k ω → M.mem v K → M.mem n d → AgreeAt M x y n v k) ∧
  (∀ n k E r b A, M.mem n ω → M.mem k ω → M.atPair T n E → M.atPair E r b →
    M.atPair U b A → ¬ M.mem k A → ∃ S, Fits M d n S ∧
      ∀ i v, M.atPair r i v → ¬ M.mem i S → AgreeAt M x y n v k)

theorem dClose (M : ZFCModel.{0}) (w K T U d x y : Nat) :
    M.D (fun s => Close M (s w) (s K) (s T) (s U) (s d) (s x) (s y)) := by
  unfold Close Fits AgreeAt
  repeat first | apply D.product | apply D.atMost | apply D.atom | apply D.atPair |
    apply D.equal | apply D.orderedEq | apply D.both | apply D.neg | apply D.imp |
    apply D.some | apply D.every

structure Blocks (M : ZFCModel.{0}) (T U P W : M.obj) : Prop where
  ranks : RankFamily M T
  bits : M.Map U M.omegaOne (M.power M.omega)
  probes : M.Product M.K M.omega P
  sites : M.Product M.omega P W

variable {T U P W v x y A : M.obj}

theorem Blocks.hit (c : Blocks M T U P W)
    (hn : M.mem n M.omega) (hv : M.mem v M.K) (hk : M.mem k M.omega) :
    M.mem (site M n v k) W := prod_hit c.sites hn (prod_hit c.probes hv hk)

theorem Blocks.row (c : Blocks M T U P W) {E b r : M.obj}
    (hn : M.mem n M.omega) (e : M.atPair T n E) (g : M.atPair E r b) :
    (M.Map r n M.K ∧ M.InjOn r n) ∧ M.mem b M.omegaOne := by
  rw [← (c.ranks _ hn).2.2 _ e] at g
  exact (c.ranks _ hn).2.1.row g

theorem agree_at (a : M.Map x W A) (b : M.Map y W A)
    (p : M.mem (site M n v k) W) :
    AgreeAt M x y n v k ↔ M.app x (site M n v k) = M.app y (site M n v k) := by
  refine ⟨fun e => e _ _ _ _ rfl rfl (a.2 _ p).2 (b.2 _ p).2,?_⟩
  rintro u s t l r rfl rfl d f
  exact (map_at a d).symm.trans (u.trans (map_at b f))

end IU1796.Lower
