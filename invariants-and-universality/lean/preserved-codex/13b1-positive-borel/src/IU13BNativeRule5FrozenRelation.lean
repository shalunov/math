import IU13BNativeRule5FrozenExists

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000
set_option maxRecDepth 8000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Scope
variable {V : ZFCModel.{0}}

open HistoryMark
/- Expose ω, zero and the intermediate packet pair to Separation.
The equivalence below leaves all primitive tables unchanged. -/
private def FrozenAt (V : ZFCModel.{0})
    (Ω Z H Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy S : V.obj) :=
  ∃ LF RF BF E D Atomic Left Right Q Body,
    (V.Rel Codes Codes LF (frozenPacketEdge V Fl)) ∧
    (V.Rel Codes Codes RF (frozenPacketEdge V Fr)) ∧
    (V.Rel Codes Codes BF (frozenPacketEdge V Bdy)) ∧
    (∀ g, V.mem g E ↔ V.Map g Ω H) ∧
    (V.Product Codes E D) ∧
    (∀ p, V.mem p Atomic ↔ V.mem p D ∧ ∃ c m g k,
        k = V.ordered c m ∧ p = V.ordered k g ∧ globalFrozenAtomic V EL ER ML MR Mk Par Var Global m c g) ∧
    (V.Rel D D Left (fun p q => ∃ c b e,
        p = V.ordered c e ∧ q = V.ordered b e ∧ V.atPair LF c b)) ∧
    (V.Rel D D Right (fun p q => ∃ c b e,
        p = V.ordered c e ∧ q = V.ordered b e ∧ V.atPair RF c b)) ∧
    (∀ p, V.mem p Q ↔ V.mem p D ∧
      (∃ c e b, p = V.ordered c e ∧ V.atPair BF c b)) ∧
    (∀ p q, V.mem p D → V.atPair Body p q → V.mem q D) ∧
    (∀ p q, V.mem p D → V.mem q D →
      (V.atPair Body p q ↔ ∃ c b e t x, p = V.ordered c e ∧ q = V.ordered b t ∧
        V.atPair BF c b ∧ V.mem x H ∧ V.atPair t Z x ∧
        ∀ n j y, V.mem n Ω → j = V.succ n → V.atPair e n y → V.atPair t j y)) ∧
    (∀ p, V.mem p S ↔ V.mem p D ∧ sharpTruthStep V Atomic Left Right Q Body S p)

private theorem frozen_at_iff {H Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy S : V.obj} :
    FrozenAt V V.omega V.empty H Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy S ↔
      FrozenGlobal V H Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy S := by
  constructor
  · rintro ⟨x,y,z,e,d,a,l,r,q,b,hx,hy,hz,he,hd,ha,rest⟩
    refine ⟨x,y,z,e,d,a,l,r,q,b,hx,hy,hz,he,hd,?_,rest⟩
    intro p
    refine (ha p).trans (and_congr_right fun _ => ?_)
    exact ⟨fun ⟨c,m,g,k,hk,h,t⟩ => ⟨c,m,g,hk ▸ h,t⟩,fun ⟨c,m,g,h,t⟩ => ⟨c,m,g,_,rfl,h,t⟩⟩
  · rintro ⟨x,y,z,e,d,a,l,r,q,b,hx,hy,hz,he,hd,ha,rest⟩
    refine ⟨x,y,z,e,d,a,l,r,q,b,hx,hy,hz,he,hd,?_,rest⟩
    intro p
    refine (ha p).trans (and_congr_right fun _ => ?_)
    exact ⟨fun ⟨c,m,g,h,t⟩ => ⟨c,m,g,_,rfl,h,t⟩,fun ⟨c,m,g,k,hk,h,t⟩ => ⟨c,m,g,hk ▸ h,t⟩⟩


/-- The whole satisfaction relation is definable internally with fixed
syntax. Thus one selector can handle an arbitrary index set of ranks. -/
theorem frozen_global_relation
    (V : ZFCModel.{0}) (I Rank Tables Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy : V.obj) :
    ∃ R, V.Rel I Tables R (fun i S => ∃ H, V.atPair Rank i H ∧
      FrozenGlobal V H Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy S) := by
  obtain ⟨R,r⟩ := V.relate I Tables
    (push Rank (push V.omega (push V.empty (push Codes (push EL (push ER (push ML (push MR (push Mk (push Par (push Var (push Global (push Fl (push Fr (V.env Bdy)))))))))))))))
    (fun s => ∃ H, V.atPair (s 2) (s 0) H ∧
      FrozenAt V (s 3) (s 4) H (s 5) (s 6) (s 7) (s 8) (s 9) (s 10) (s 11) (s 12)
        (s 13) (s 14) (s 15) (s 16) (s 1))
    (by
      unfold FrozenAt IU16410.ZFCModel.Rel Sets.Product frozenPacketEdge globalFrozenAtomic frozenNameUnion
        frozenAtomic frozenRead sharpTruthStep
      sets16410)
  change V.Rel I Tables R (fun i S => ∃ H, V.atPair Rank i H ∧
      FrozenAt V V.omega V.empty H Codes EL ER ML MR Mk Par Var Global Fl Fr Bdy S) at r
  refine ⟨R,r.1,?_⟩
  intro i S ii st
  exact (r.2 _ _ ii st).trans (exists_congr fun _ => and_congr Iff.rfl frozen_at_iff)

end IU13B1.RankClock.Rule5.Scope
