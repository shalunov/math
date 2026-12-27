import SmallLevels1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

/-- Simultaneous evaluation of an internally indexed tuple in a row. -/
def Subst (M : ZFCModel.{0}) (r j y : M.obj) :=
  ∀ i t x, M.atPair j i t → M.atPair r t x → M.atPair y i x

def Holds (M : ZFCModel.{0}) (r j C : M.obj) :=
  ∃ y, M.mem y C ∧ Subst M r j y

/-- A complete trace, including repetitions of variables. F consists of
    extensions of predicates on assignments. The last parameter is included. -/
def TraceAt (M : ZFCModel.{0}) (ω F r i T : M.obj) :=
  ∀ z, M.mem z T ↔ ∃ C j a, z = M.ordered C j ∧ M.mem C F ∧
    a = M.succ i ∧ M.Map j ω a ∧ Holds M r j C

def Label (M : ZFCModel.{0}) (ω F r i z : M.obj) :=
  ∃ T, z = M.ordered i T ∧ TraceAt M ω F r i T

def Semantics (M : ZFCModel.{0}) (X F : M.obj) :=
  ∀ C, M.mem C F → ∀ y, M.mem y C → M.Map y M.omega X

variable {F r j y A C i z T : M.obj}

theorem subst_iff (mr : M.Map r A X) (mj : M.Map j M.omega A) (my' : M.Map y M.omega X) :
    Subst M r j y ↔ ∀ t, M.mem t M.omega → M.app y t = M.app r (M.app j t) := by
  constructor
  · intro s t ht
    exact map_at my' (s _ _ _ (mj.2 _ ht).2 (mr.2 _ (mj.2 _ ht).1).2)
  · intro s t b x p q
    have ht := (pair_domain mj p).1
    rw [← map_at mj p] at q
    rw [← map_at mr q,← s _ ht]
    exact (my'.2 _ ht).2

theorem holds_iff (h : Semantics M X F) (hc : M.mem C F) (mr : M.Map r A X)
    (mj : M.Map j M.omega A) (my' : M.Map y M.omega X) (s : Subst M r j y) :
    Holds M r j C ↔ M.mem y C := by
  refine ⟨?_,fun e => ⟨y,e,s⟩⟩
  rintro ⟨x,hx,e⟩
  have m := h _ hc _ hx
  have xy := map_unique m my' (fun a ha =>
    ((subst_iff mr mj m).mp e _ ha).trans (((subst_iff mr mj my').mp s _ ha).symm))
  exact xy ▸ hx

theorem succ_inside (h : M.mem i A) (o : M.Ordinal A) : M.sub (M.succ i) A := by
  intro b hb
  exact ((M.mem_succ _ _).mp hb).elim (o.1 _ h _) (fun e => e.symm ▸ h)

theorem trace_exists {U P : M.obj} (u : ∀ f, M.mem f U ↔ M.Map f M.omega M.K)
    (p : M.Product F U P) (r : M.obj) (hi : M.mem i M.K) :
    ∃ T, M.mem T (M.power P) ∧ TraceAt M M.omega F r i T := by
  obtain ⟨D,d⟩ := M.cut P (push F (push M.omega (push (M.succ i) (M.env r))))
    (fun s => ∃ C j, s 0 = M.ordered C j ∧ M.mem C (s 1) ∧
      M.Map j (s 2) (s 3) ∧ Holds M (s 4) j C) (by unfold Holds Subst; sets16410)
  refine ⟨D,(M.laws.power_spec _ _).mpr (fun _ h => ((d _).mp h).1),fun z => ?_⟩
  constructor
  · intro h
    obtain ⟨C,j,e,hc,mj,s⟩ := ((d _).mp h).2
    exact ⟨C,j,_,e,hc,rfl,mj,s⟩
  · rintro ⟨C,j,_,rfl,hc,rfl,mj,s⟩
    have m := widen mj (succ_inside hi M.laws.K_spec.1.1.1)
    exact (d _).mpr ⟨prod_hit p hc ((u _).mpr m),C,j,rfl,hc,mj,s⟩

theorem TraceAt.eval (h : TraceAt M M.omega F r i T) (hc : M.mem C F)
    (mj : M.Map j M.omega (M.succ i)) :
    M.mem (M.ordered C j) T ↔ Holds M r j C := by
  refine ⟨?_,fun s => (h _).mpr ⟨C,j,_,rfl,hc,rfl,mj,s⟩⟩
  intro t
  obtain ⟨B,k,_,e,_,_,_,s⟩ := (h _).mp t
  obtain ⟨rfl,rfl⟩ := ordered_inj e
  exact s

theorem Label.unique {w : M.obj} (a : Label M M.omega F r i z)
    (b : Label M M.omega F r i w) : z = w := by
  obtain ⟨T,rfl,t⟩ := a
  obtain ⟨U,rfl,u⟩ := b
  rw [M.laws.ext T U (fun x => (t x).trans (u x).symm)]

theorem Label.level {q b : M.obj} (a : Label M M.omega F r i z)
    (c : Label M M.omega F q b z) : i = b := by
  obtain ⟨T,rfl,_⟩ := a
  obtain ⟨U,e,_⟩ := c
  exact (ordered_inj e).1

theorem Label.transfer {q : M.obj} (a : Label M M.omega F r i z)
    (b : Label M M.omega F q i z) (hc : M.mem C F)
    (mj : M.Map j M.omega (M.succ i)) :
    Holds M r j C ↔ Holds M q j C := by
  obtain ⟨T,rfl,t⟩ := a
  obtain ⟨U,e,u⟩ := b
  obtain rfl := (ordered_inj e).2
  exact (t.eval hc mj).symm.trans (u.eval hc mj)

theorem Label.prefix {q b w : M.obj} (a : Label M M.omega F r i z)
    (d : Label M M.omega F q i z) (hi : M.mem i M.K)
    (hb : M.mem b (M.succ i)) (e : Label M M.omega F r b w) :
    Label M M.omega F q b w := by
  obtain ⟨T,rfl,t⟩ := e
  have sub : M.sub (M.succ b) (M.succ i) := by
    rcases (M.mem_succ _ _).mp hb with h|rfl
    · intro x hx
      apply (M.mem_succ _ _).mpr
      apply Or.inl
      exact ((M.mem_succ _ _).mp hx).elim (M.laws.K_spec.1.1.1.2.1 _ hi _ h _)
        (fun e => e.symm ▸ h)
    · exact fun _ h => h
  refine ⟨T,rfl,fun x => (t _).trans ?_⟩
  constructor
  · rintro ⟨C,j,_,e,hc,rfl,mj,s⟩
    exact ⟨C,j,_,e,hc,rfl,mj,(a.transfer d hc (widen mj sub)).mp s⟩
  · rintro ⟨C,j,_,e,hc,rfl,mj,s⟩
    exact ⟨C,j,_,e,hc,rfl,mj,(a.transfer d hc (widen mj sub)).mpr s⟩

end IU1796.History
