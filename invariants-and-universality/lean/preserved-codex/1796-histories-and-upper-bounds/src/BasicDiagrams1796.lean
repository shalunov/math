import AmalgamateRows1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

/-- The solution set of a transported formula on a tuple of singleton
    names. The tuple can repeat variables arbitrarily inside the model. -/
def Basic (M : ZFCModel.{0}) (K ω X N F W A D : M.obj) :=
  ∃ r f j b C, M.Map r K X ∧ M.Map f K N ∧
    (∀ i z, M.atPair f i z → Label M ω F r i z) ∧
    M.Map j ω K ∧ M.Map b ω A ∧ Subst M f j b ∧
    M.mem C F ∧ Holds M r j C ∧
    ∀ Y, M.mem Y D ↔ M.mem Y W ∧ Holds M Y b C

def Diagrams (M : ZFCModel.{0}) (X N F W L : M.obj) :=
  ∀ D, M.mem D L ↔ ∃ A, M.sub A N ∧ FiniteSet M A ∧ Basic M M.K M.omega X N F W A D

theorem dBasic (M : ZFCModel.{0}) (K ω X N F W A D : Nat) :
    M.D (fun s => Basic M (s K) (s ω) (s X) (s N) (s F) (s W) (s A) (s D)) := by
  unfold Basic Label TraceAt Holds Subst
  sets16410

variable {N F W L A B D U : M.obj}

theorem diagrams (M : ZFCModel.{0}) (X N F W : M.obj) :
    ∃ L, Diagrams M X N F W L := by
  obtain ⟨L,d⟩ := M.cut (M.power W)
    (push N (push M.omega (push M.K (push X (push F (M.env W))))))
    (fun s => ∃ A, M.sub A (s 1) ∧ (∃ n, M.mem n (s 2) ∧ M.Equinum A n) ∧
      Basic M (s 3) (s 2) (s 4) (s 1) (s 5) (s 6) A (s 0))
    (by apply D.some; apply D.both; apply D.sub; apply D.both
        · sets16410
        · apply dBasic)
  refine ⟨L,fun D => ⟨fun h => ((d _).mp h).2,fun p => (d _).mpr ⟨?_,p⟩⟩⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,q⟩ := p
  exact (M.laws.power_spec _ _).mpr (fun _ h => ((q _).mp h).1)

theorem Basic.enlarge (p : Basic M M.K M.omega X N F W A D) (s : M.sub A B) :
    Basic M M.K M.omega X N F W B D := by
  obtain ⟨r,f,j,b,C,m,n,h,u,v,q,a,c,t⟩ := p
  exact ⟨r,f,j,b,C,m,n,h,u,widen v s,q,a,c,t⟩

theorem combined_support (h : Diagrams M X N F W L) (fin : FiniteSet M U) (l : M.sub U L) :
    ∃ A, M.sub A N ∧ FiniteSet M A ∧ ∀ D, M.mem D U → Basic M M.K M.omega X N F W A D := by
  obtain ⟨H,b⟩ := M.cut (M.power N) (M.env M.omega)
    (fun s => ∃ n, M.mem n (s 1) ∧ M.Equinum (s 0) n) (by sets16410)
  have e (A) : M.mem A H ↔ M.sub A N ∧ FiniteSet M A :=
    (b _).trans (and_congr (M.laws.power_spec _ _) Iff.rfl)
  obtain ⟨R,t⟩ := M.relate U H
    (push M.K (push M.omega (push X (push N (push F (M.env W))))))
    (fun s => Basic M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 1) (s 0)) (by apply dBasic)
  change M.Rel U H R (fun D A => Basic M M.K M.omega X N F W A D) at t
  have start : M.mem M.empty H := (e _).mpr ⟨fun _ p => (M.laws.empty_spec _ p).elim,empty_finite M⟩
  obtain ⟨A,a,q⟩ := finite_tests fin t ⟨M.empty,start⟩ (by
    intro D C hd hc
    obtain ⟨B,s,y,g⟩ := (h _).mp (l _ hd)
    obtain ⟨v,w⟩ := (e _).mp hc
    let E := M.sUnion (M.pair B C)
    have split (x) : M.mem x E ↔ M.mem x B ∨ M.mem x C := by
      unfold E
      rw [M.laws.union_spec]
      constructor
      · rintro ⟨_,ht,p⟩
        rcases (M.laws.pair_spec _ _ _).mp ht with rfl|rfl
        · exact .inl p
        · exact .inr p
      · rintro (p|p)
        · exact ⟨_,(M.laws.pair_spec _ _ _).mpr (.inl rfl),p⟩
        · exact ⟨_,(M.laws.pair_spec _ _ _).mpr (.inr rfl),p⟩
    have sub : M.sub E N := fun _ p => ((split _).mp p).elim (s _) (v _)
    exact ⟨E,(e _).mpr ⟨sub,finite_union y w⟩,g.enlarge (fun _ p => (split _).mpr (.inl p)),
      fun _ _ z => z.enlarge (fun _ p => (split _).mpr (.inr p))⟩)
  exact ⟨A,((e _).mp a).1,((e _).mp a).2,q⟩

end IU1796.History
