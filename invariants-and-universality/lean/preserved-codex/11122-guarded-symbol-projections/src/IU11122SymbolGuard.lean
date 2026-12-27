import IU11122SymbolRow

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {S Q J B π ρ α β δ d E H Y G M dflt K F : V.obj}
variable {x y z n q r t u v w f g a L U : V.obj}

/-- Bounded versions of the four tests, on subsets of the rational pool. -/
def PoolCut (V : ZFCModel.{0}) (Q u : V.obj) :=
  (∃ q, V.mem q Q ∧ V.mem q u) ∧ (∃ q, V.mem q Q ∧ ¬ V.mem q u) ∧
  (∀ q, V.mem q Q → V.mem q u → ∃ r, V.mem r Q ∧ LessQ V q r ∧ V.mem r u) ∧
  ∀ q, V.mem q Q → ∀ r, V.mem r Q → LessQ V q r → V.mem r u → V.mem q u

theorem pool_cut_iff (hq : ∀ q, V.mem q Q ↔ SignedQ V q) (sub : V.sub u Q) :
    PoolCut V Q u ↔ SignedCut V u := by
  have sq (s) (m : V.mem s u) := (hq s).mp (sub s m)
  constructor
  · rintro ⟨⟨q,_,hit⟩,⟨r,mr,miss⟩,round,down⟩
    refine ⟨⟨q,hit⟩,⟨r,(hq r).mp mr,miss⟩,?_,?_⟩
    · intro s ms
      obtain ⟨t,_,lt,mt⟩ := round s (sub s ms) ms
      exact ⟨sq s ms,t,mt,(lessQ_iff.mp lt).2.2⟩
    intro s t cs mt lt
    exact down _ ((hq _).mpr cs) _ (sub _ mt) (lessQ_iff.mpr ⟨cs,sq _ mt,lt⟩) mt
  rintro ⟨⟨q,hit⟩,⟨r,sr,miss⟩,round,down⟩
  refine ⟨⟨q,sub _ hit,hit⟩,⟨r,(hq _).mpr sr,miss⟩,?_,?_⟩
  · intro s _ ms
    obtain ⟨cs,t,mt,lt⟩ := round s ms
    exact ⟨t,sub _ mt,lessQ_iff.mpr ⟨cs,sq _ mt,lt⟩,mt⟩
  exact fun s sm t _ lt mt => down s t ((hq _).mp sm) mt (lessQ_iff.mp lt).2.2

/-- Roundedness is tested by a union of higher rational cylinders
for every present code. Both quantifiers have coded relations. -/
theorem obs_pool_round (rb : Rays V (V.power Q) δ) (en : Enumerated V Q) :
    Observed V (V.power Q) δ (fun u => ∀ q, V.mem q Q → V.mem q u →
      ∃ r, V.mem r Q ∧ LessQ V q r ∧ V.mem r u) := by
  let R : GroundRelation V := fun s q u =>
    V.mem q u → ∃ r, V.mem r (s 0) ∧ LessQ V q r ∧ V.mem r u
  have dr : InternallyCodedRelation V R := fun i q u =>
    (D.atom V q u).imp (D.some ((D.atom V 0 (i 0+1)).both
      ((dLessQ V (q+1) 0).both (D.atom V 0 (u+1)))))
  refine obs_all rb.1 en dr (V.env Q) ?_
  intro q _
  let T : GroundRelation V := fun s r u => LessQ V (s 0) r ∧ V.mem r u
  have dt : InternallyCodedRelation V T := fun i r u =>
    (dLessQ V (i 0) r).both (D.atom V r u)
  have higher := obs_some rb.1 en dt (V.env q)
    (fun r _ => obs_and rb.1 (obs_const rb.1 _) (obs_ray rb r))
  exact obs_congr (obs_or rb.1 (obs_not rb.1 (obs_ray rb q)) higher)
    (fun _ _ => imp_iff_not_or.symm)

/-- Downward closure includes comparisons of noncanonical fraction codes. -/
theorem obs_pool_down (rb : Rays V (V.power Q) δ) (en : Enumerated V Q) :
    Observed V (V.power Q) δ (fun u => ∀ q, V.mem q Q → ∀ r, V.mem r Q →
      LessQ V q r → V.mem r u → V.mem q u) := by
  let R : GroundRelation V := fun s q u =>
    ∀ r, V.mem r (s 0) → LessQ V q r → V.mem r u → V.mem q u
  have dr : InternallyCodedRelation V R := fun i q u =>
    D.every ((D.atom V 0 (i 0+1)).imp ((dLessQ V (q+1) 0).imp
      ((D.atom V 0 (u+1)).imp (D.atom V (q+1) (u+1)))))
  refine obs_all rb.1 en dr (V.env Q) ?_
  intro q _
  let T : GroundRelation V := fun s r u => LessQ V (s 0) r → V.mem r u → V.mem (s 0) u
  have dt : InternallyCodedRelation V T := fun i r u =>
    (dLessQ V (i 0) r).imp ((D.atom V r u).imp (D.atom V (i 0) u))
  refine obs_all rb.1 en dt (V.env q) ?_
  intro r _
  exact obs_imp rb.1 (LessQ V q r) (obs_congr
    (obs_or rb.1 (obs_not rb.1 (obs_ray rb r)) (obs_ray rb q))
    (fun _ _ => imp_iff_not_or.symm))

/-- The guard lives in the cylinder algebra on P(Q). The actual Q
supplied by Slots is internally enumerable, including the code of zero. -/
theorem obs_signed_guard (sl : Slots V J Q B π ρ) (rb : Rays V (V.power Q) δ) :
    Observed V (V.power Q) δ (SignedCut V) := by
  have en : Enumerated V Q := onto_of_small (signed_count sl.1 sl.2.1)
    ⟨_,(sl.2.1 _).mpr (sign_plus 0 N.one_pos)⟩
  let R : GroundRelation V := fun _ q u => V.mem q u
  have dr : InternallyCodedRelation V R := fun _ q u => D.atom V q u
  have dn : InternallyCodedRelation V (fun s q u => ¬ R s q u) :=
    fun i q u => D.neg (dr i q u)
  have hit := obs_some rb.1 en dr (V.env Q) (fun q _ => obs_ray rb q)
  have miss := obs_some rb.1 en dn (V.env Q) (fun q _ => obs_not rb.1 (obs_ray rb q))
  have tests : Observed V (V.power Q) δ (PoolCut V Q) :=
    obs_and rb.1 hit (obs_and rb.1 miss (obs_and rb.1 (obs_pool_round rb en) (obs_pool_down rb en)))
  exact obs_congr tests fun _ mu => pool_cut_iff sl.2.1 ((V.laws.power_spec _ _).mp mu)

end
end IU11122
