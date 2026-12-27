import IU11122SignedIsomorphism

set_option maxHeartbeats 10000000
set_option maxRecDepth 3600
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L : N V}

/-- Strict negativity of a rational is membership in the signed zero cut. -/
def ZeroCut (V : ZFCModel.{0}) (z : V.obj) :=
  ∀ s, V.mem s z ↔ SignedQ V s ∧ SignedLT V s (plusQ 0 1)

theorem zero_minus (hz : ZeroCut V z) (ha : 0 < A) (hb : 0 < B) :
    V.mem (minusQ A B) z := (hz _).mpr ⟨sign_minus ha hb,lt_mp _ _ _ _⟩

theorem zero_plus (hz : ZeroCut V z) (a : N V) (hb : 0 < B) :
    ¬ V.mem (plusQ a B) z := by
  intro m
  have l := (lt_pp hb N.one_pos).mp ((hz _).mp m).2
  rw [zero_mul] at l
  exact l.not_ge (N.nonneg _)

theorem zero_unique (h : ZeroCut V z) (k : ZeroCut V x) : z = x :=
  V.laws.ext _ _ fun s => (h s).trans (k s).symm

theorem mid_half : highQ (0 : N V) 1 = frac 1 (1+1) := by
  simp [highQ,denomQ]

theorem half_zero (hw : Weight (1 : N V) (1+1) a) (ps : Psi V a z) :
    ZeroCut V z := by
  have mid := (rise_plus (0 : N V) N.one_pos).bridge
  rw [mid_half] at mid
  intro s
  constructor
  · intro m
    obtain ⟨q,mq,b⟩ := (ps s).mp m
    exact ⟨b.valid.1,(bridge_order b mid).mpr ((hw _).mp mq).2⟩
  rintro ⟨sq,l⟩
  obtain ⟨q,b⟩ := sq.rise
  exact (ps s).mpr ⟨q,(hw _).mpr ⟨b.valid.2.1,(bridge_order b.bridge mid).mp l⟩,b.bridge⟩

theorem middle_iff (cx : SignedCut V x) (ph : Phi V x y)
    (hw : Weight (1 : N V) (1+1) a) : y = a ↔ ZeroCut V x := by
  constructor
  · rintro rfl
    exact half_zero hw (psi_phi cx ph)
  intro hz
  obtain ⟨z,ps⟩ := make_psi V a
  obtain rfl := zero_unique hz (half_zero hw ps)
  obtain ⟨I,t,int,mt,ht⟩ := make_interval V
  have eq := weight_unique hw ht
  exact phi_unique ph (phi_psi (normalized_interval int (eq.symm ▸ mt)) ps)

/-- Internal strict total order on the signed cuts. -/
theorem signed_trichotomy (cx : SignedCut V x) (cy : SignedCut V y) :
    LT V.toSets x y ∨ x = y ∨ LT V.toSets y x := by
  by_cases eq : x = y
  · exact .inr (.inl eq)
  by_cases sub : V.sub x y
  · exact .inl ⟨sub,eq⟩
  refine .inr (.inr ⟨?_,Ne.symm eq⟩)
  intro s m
  by_contra n
  exact sub fun t mt => cy.2.2.2 _ _ (cx.2.2.1 _ mt).1 m
    (signed_cross cx mt (cy.2.2.1 _ m).1 n)

theorem signed_duplicate (cx : SignedCut V x) (hs : SignedQ V s) (ht : SignedQ V t)
    (l : ¬ SignedLT V s t) (r : ¬ SignedLT V t s) : V.mem s x ↔ V.mem t x :=
  ⟨fun m => Classical.byContradiction fun n => l (signed_cross cx m ht n),
   fun m => Classical.byContradiction fun n => r (signed_cross cx m hs n)⟩

theorem duplicate_plus (cx : SignedCut V x) (hb : 0 < B) (hd : 0 < D)
    (e : A*D = C*B) : V.mem (plusQ A B) x ↔ V.mem (plusQ C D) x :=
  signed_duplicate cx (sign_plus _ hb) (sign_plus _ hd)
    (mt (lt_pp hb hd).mp e.not_lt) (mt (lt_pp hd hb).mp e.symm.not_lt)

theorem duplicate_minus (cx : SignedCut V x) (ha : 0 < A) (hb : 0 < B)
    (hc : 0 < C) (hd : 0 < D) (e : A*D = C*B) :
    V.mem (minusQ A B) x ↔ V.mem (minusQ C D) x :=
  signed_duplicate cx (sign_minus ha hb) (sign_minus hc hd)
    (mt (lt_mm hb hd).mp e.symm.not_lt) (mt (lt_mm hd hb).mp e.not_lt)

/-- The two excluded endpoints cannot occur as normalized cuts. -/
theorem excludes_endpoints (cx : SignedCut V x) (ph : Phi V x y)
    (ho : UnitOne V.toSets o) : y ≠ V.empty ∧ LT V.toSets y o := by
  obtain ⟨_,ne,u,hu,lt⟩ := phi_normalized cx ph
  have e := V.laws.ext u o fun q => (hu q).trans (ho q).symm
  exact ⟨ne,e ▸ lt⟩

end
end IU11122
