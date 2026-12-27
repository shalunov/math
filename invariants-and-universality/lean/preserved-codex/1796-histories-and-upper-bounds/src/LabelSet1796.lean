import InitialTheory1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {F N r i T z : M.obj}

/-- All realized, level-tagged profiles. Rows are actual functions in M. -/
def Alphabet (M : ZFCModel.{0}) (X F N : M.obj) :=
  ∀ z, M.mem z N ↔ ∃ r i, M.Map r M.K X ∧ M.mem i M.K ∧ Label M M.omega F r i z

theorem alphabet (M : ZFCModel.{0}) (X F : M.obj) : ∃ N, Alphabet M X F N := by
  obtain ⟨U,u⟩ := M.map_space M.omega M.K
  obtain ⟨P,p⟩ := M.cartesian F U
  obtain ⟨Z,q⟩ := M.cartesian M.K (M.power P)
  obtain ⟨N,n⟩ := M.cut Z (push M.K (push X (push M.omega (M.env F))))
    (fun s => ∃ r i, M.Map r (s 1) (s 2) ∧ M.mem i (s 1) ∧
      Label M (s 3) (s 4) r i (s 0)) (by unfold Label TraceAt Holds Subst; sets16410)
  refine ⟨N,fun z => ⟨fun h => ((n _).mp h).2,?_⟩⟩
  rintro h
  refine (n _).mpr ⟨?_,h⟩
  obtain ⟨r,i,_,hi,l⟩ := h
  obtain ⟨T,ht,t⟩ := trace_exists u p r hi
  rw [l.unique (w := M.ordered i T) ⟨T,rfl,t⟩]
  exact prod_hit q hi ht

def Naming (M : ZFCModel.{0}) (F N r f : M.obj) :=
  M.Map f M.K N ∧ ∀ i, M.mem i M.K → Label M M.omega F r i (M.app f i)

theorem Alphabet.name (h : Alphabet M X F N) (mr : M.Map r M.K X) :
    ∃ f, Naming M F N r f := by
  obtain ⟨U,u⟩ := M.map_space M.omega M.K
  obtain ⟨P,p⟩ := M.cartesian F U
  obtain ⟨D,d⟩ := M.relate M.K N (push M.omega (push F (M.env r)))
    (fun s => Label M (s 2) (s 3) (s 4) (s 0) (s 1))
    (by unfold Label TraceAt Holds Subst; sets16410)
  change M.Rel M.K N D (Label M M.omega F r) at d
  apply ZFCModel.select d
  intro i hi
  obtain ⟨T,_,t⟩ := trace_exists u p r hi
  exact ⟨_,(h _).mpr ⟨r,i,mr,hi,T,rfl,t⟩,T,rfl,t⟩

theorem Naming.inj {f : M.obj} (n : Naming M F N r f) : M.InjOn f M.K := by
  intro i j hi hj e
  exact (n.2 _ hi).level (e.symm ▸ n.2 _ hj : Label M M.omega F r j (M.app f i))

theorem Label.box {U P : M.obj} (u : ∀ j, M.mem j U ↔ M.Map j M.omega (M.succ i))
    (p : M.Product F U P) (l : Label M M.omega F r i z) :
    ∃ t, M.mem t (M.power P) ∧ z = M.ordered i t := by
  obtain ⟨T,rfl,t⟩ := l
  refine ⟨T,(M.laws.power_spec _ _).mpr ?_,rfl⟩
  intro a ha
  obtain ⟨C,j,_,rfl,hc,rfl,mj,_⟩ := (t _).mp ha
  exact prod_hit p hc ((u _).mpr mj)

/-- Each fiber is strictly smaller than K. Only the two local power
    estimates are used, regardless of the cofinality of K. -/
theorem fiber_bound (gch : M.GCH) (small : Below M F) (hi : M.mem i M.K)
    {B : M.obj} (h : ∀ x, M.mem x B → ∃ r, Label M M.omega F r i x) : Below M B := by
  obtain ⟨U,u⟩ := M.map_space M.omega (M.succ i)
  obtain ⟨P,p⟩ := M.cartesian F U
  have b := (omega_below M).space (successor_below hi) gch u
  apply ((small.prod b p).pow gch).mono
  obtain ⟨R,d⟩ := M.relate B (M.power P) (M.env i)
    (fun s => s 0 = M.ordered (s 2) (s 1)) (by sets16410)
  change M.Rel B (M.power P) R (fun x y => x = M.ordered i y) at d
  apply disjoint_codes d
  · intro x hx
    obtain ⟨_,l⟩ := h _ hx
    exact l.box u p
  · exact fun _ _ _ _ _ _ e a => e.trans a.symm

theorem Alphabet.size (h : Alphabet M X F N) (gch : M.GCH) (small : Below M F) :
    M.AtMost N M.K := by
  obtain ⟨R,d⟩ := M.relate M.K N (M.env N)
    (fun s => ∃ t, s 1 = M.ordered (s 0) t) (by sets16410)
  change M.Rel M.K N R (fun i z => ∃ t, z = M.ordered i t) at d
  apply cover_bound (r := R) M.laws.K_spec.1 (M.refl_bound M.K)
  · intro z hz
    obtain ⟨_,i,_,hi,T,e,_⟩ := (h _).mp hz
    exact ⟨i,hi,(d.2 _ _ hi hz).mpr ⟨T,e⟩⟩
  · intro i hi B b
    apply (fiber_bound gch small hi (B := B) ?_).le
    intro z hz
    obtain ⟨hn,p⟩ := (b _).mp hz
    obtain ⟨T,rfl⟩ := (d.2 _ _ hi hn).mp p
    obtain ⟨r,j,_,_,l⟩ := (h _).mp hn
    refine ⟨r,?_⟩
    have eq : i = j := by
      obtain ⟨_,e,_⟩ := l
      exact (ordered_inj e).1
    exact eq.symm ▸ l

end IU1796.History
