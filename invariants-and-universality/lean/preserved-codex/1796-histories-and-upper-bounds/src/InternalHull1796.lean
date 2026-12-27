import BinarySteps1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {A P R B C u : M.obj}

theorem nested (v : M.Map u M.omega (M.power A))
    (grows : ∀ i, M.mem i M.omega → M.sub (M.app u i) (M.app u (M.succ i))) :
    ∀ i, M.mem i M.omega → ∀ j, M.mem j i → M.sub (M.app u j) (M.app u i) := by
  let I (i : M.obj) := ∀ j x y, M.mem j i → M.atPair u j x → M.atPair u i y → M.sub x y
  have aux : ∀ i, M.mem i M.omega → I i := by
    refine M.induct (M.env u) (fun s => ∀ j x y, M.mem j (s 0) → M.atPair (s 1) j x →
      M.atPair (s 1) (s 0) y → M.sub x y) (by sets16410) ?_ ?_
    · exact fun _ _ _ h => (M.laws.empty_spec _ h).elim
    · intro i hi ih
      change I i at ih
      change I (M.succ i)
      intro j x y hj jx iy z hz
      rw [← map_at v iy]
      apply grows i hi
      rcases (M.mem_succ _ _).mp hj with h|rfl
      · exact ih _ _ _ h jx (v.2 _ hi).2 _ hz
      · rw [map_at v jx]
        exact hz
  exact fun i hi j hj => aux _ hi j _ _ hj (v.2 _ (M.omega_ord.1 _ hi _ hj)).2 (v.2 _ hi).2

def ClosedRules (M : ZFCModel.{0}) (A P R F : M.obj) :=
  ∀ a x y z, M.mem a P → M.mem x F → M.mem y F → M.mem z A → Rule M R a x y z → M.mem z F

/-- Internal finitary algebra closure. Both the iteration and its union
    belong to M, even if its natural numbers are externally ill-founded. -/
theorem System.hull (r : System M A P R) (hk : M.InfiniteCard k)
    (hp : M.AtMost P k) (hb : M.AtMost B k) (s : M.sub B A) :
    ∃ F, M.sub B F ∧ M.sub F A ∧ M.AtMost F k ∧ ClosedRules M A P R F := by
  obtain ⟨u,m,zero,v⟩ := r.tower hk hp hb s
  have sub (i) (hi : M.mem i M.omega) := (M.laws.power_spec _ _).mp (m.2 _ hi).1
  have mono := nested m (fun i hi => (v i hi).2.grows r (sub i hi))
  obtain ⟨D,d⟩ := M.relate M.omega A (M.env u)
    (fun a => ∃ C, M.atPair (a 2) (a 0) C ∧ M.mem (a 1) C) (by sets16410)
  have hit (i z) (hi : M.mem i M.omega) (hz : M.mem z A) :
      M.atPair D i z ↔ M.mem z (M.app u i) := by
    rw [d.2 _ _ hi hz]
    refine ⟨?_,fun h => ⟨_,(m.2 _ hi).2,h⟩⟩
    rintro ⟨C,t,e⟩
    change M.atPair u i C at t
    rw [map_at m t]
    exact e
  obtain ⟨F,h⟩ := M.cut A (push M.omega (M.env D))
    (fun a => ∃ i, M.mem i (a 1) ∧ M.atPair (a 2) i (a 0)) (by sets16410)
  change ∀ x, M.mem x F ↔ M.mem x A ∧ ∃ i, M.mem i M.omega ∧ M.atPair D i x at h
  have inc (i) (hi : M.mem i M.omega) : M.sub (M.app u i) F := by
    intro x hx
    have a := sub _ hi _ hx
    exact (h _).mpr ⟨a,i,hi,(hit _ _ hi a).mpr hx⟩
  refine ⟨F,zero ▸ inc _ M.laws.infinity.1.1,fun _ hx => ((h _).mp hx).1,?_,?_⟩
  · apply cover_bound (r := D) hk (omega_le hk) (fun _ hx => ((h _).mp hx).2)
    intro i hi U t
    refine ZFCModel.trans (sub_bound ?_) (v i hi).1
    intro x hx
    obtain ⟨a,b⟩ := (t _).mp hx
    exact (hit _ _ hi ((h _).mp a).1).mp b
  · intro a x y z ha hx hy hz p
    obtain ⟨b,i,hi,q⟩ := (h _).mp hx
    obtain ⟨c,j,hj,w⟩ := (h _).mp hy
    have u1 := (hit _ _ hi b).mp q
    have u2 := (hit _ _ hj c).mp w
    suffices same : ∃ l, M.mem l M.omega ∧ M.mem x (M.app u l) ∧ M.mem y (M.app u l) by
      obtain ⟨l,hl,px,py⟩ := same
      exact inc _ (M.laws.infinity.1.2 _ hl) _
        (((v _ hl).2 _).mpr ⟨hz,a,x,y,ha,px,py,p⟩)
    rcases M.omega_ord.2.2 _ _ hi hj with rfl|ij|ji
    · exact ⟨_,hi,u1,u2⟩
    · exact ⟨_,hj,mono _ hj _ ij _ u1,u2⟩
    · exact ⟨_,hi,u1,mono _ hi _ ji _ u2⟩

end IU1796.History
