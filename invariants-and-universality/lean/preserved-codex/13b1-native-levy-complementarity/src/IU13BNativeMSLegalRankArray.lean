import IU13BNativeMSLegalWellfounded

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

def ExactStageRank (M : ZFCModel.{0}) (i Y C h θ z f : M.obj) :=
  SupportMap M f Y θ ∧
  ∀ a b, M.mem a Y → M.atPair f a b →
    (M.mem a C → ∃ g, g = M.ordered i a ∧ M.atPair h g b) ∧
    (¬M.mem a C → b = z)

theorem actual_total_legal_rank_array {I Y V C W N h θ : M.obj}
    (ym : M.Map Y I V) (cm : M.Map C I W)
    (hm : M.Map h N θ) (z : M.mem M.empty θ)

    (inN : ∀ i a, M.mem i I → M.mem a (M.app C i) → M.mem (M.ordered i a) N) :
    ∃ S F, M.Map F I S ∧ ∀ i, M.mem i I →
      ExactStageRank M i (M.app Y i) (M.app C i) h θ M.empty (M.app F i) := by
  obtain ⟨P,p⟩ := M.cartesian (M.sUnion V) θ
  obtain ⟨R,r⟩ := M.relate I (M.power P)
    (push Y (push C (push h (push θ (M.env M.empty)))))
    (fun q => ∃ A B, M.atPair (q 2) (q 0) A ∧ M.atPair (q 3) (q 0) B ∧
      ExactStageRank M (q 0) A B (q 4) (q 5) (q 6) (q 1))
    (by unfold ExactStageRank SupportMap; sets16410)
  change M.Rel I (M.power P) R (fun i f => ∃ A B, M.atPair Y i A ∧ M.atPair C i B ∧
    ExactStageRank M i A B h θ M.empty f) at r
  obtain ⟨F,fm,read⟩ := select r (by
    intro i ii
    obtain ⟨f,rel⟩ := M.relate (M.app Y i) θ (push (M.app C i) (push i (push h (M.env M.empty))))
      (fun q => (M.mem (q 0) (q 2) ∧ ∃ g, g = M.ordered (q 3) (q 0) ∧ M.atPair (q 4) g (q 1)) ∨
        (¬M.mem (q 0) (q 2) ∧ q 1 = q 5)) (by sets16410)
    change M.Rel (M.app Y i) θ f (fun a b =>
      (M.mem a (M.app C i) ∧ ∃ g, g = M.ordered i a ∧ M.atPair h g b) ∨
      (¬M.mem a (M.app C i) ∧ b = M.empty)) at rel
    obtain ⟨m,read⟩ := rel.map (by
      intro a ay
      by_cases ac : M.mem a (M.app C i)
      · have x := hm.2 _ (inN _ _ ii ac)
        refine ⟨_,x.1,.inl ⟨ac,_,rfl,x.2⟩,?_⟩
        rintro b _ (⟨_,_,rfl,hb⟩|⟨no,_⟩)
        · exact (map_at hm hb).symm
        · exact (no ac).elim
      · exact ⟨_,z,.inr ⟨ac,rfl⟩,fun _ _ h =>
          h.elim (fun w => (ac w.1).elim) And.right⟩)
    have stock : M.mem f (M.power P) := (M.laws.power_spec _ _).mpr (fun a af => by
      obtain ⟨t,ty,rfl⟩ := m.1 _ af
      exact (p _).mpr ⟨_,_,(M.laws.union_spec _ _).mpr ⟨_,(ym.2 _ ii).1,ty⟩,(m.2 _ ty).1,rfl⟩)
    refine ⟨f,stock,_,_,(ym.2 _ ii).2,(cm.2 _ ii).2,supportMap_iff.mpr m,?_⟩
    intro a b ay ab
    rw [←map_at m ab]
    rcases read _ ay with ⟨ac,p⟩ | ⟨nc,e⟩
    · exact ⟨fun _ => p,fun h => (h ac).elim⟩
    · exact ⟨fun h => (nc h).elim,fun _ => e⟩)
  refine ⟨_,F,fm,fun i ii => ?_⟩
  obtain ⟨A,B,ya,cb,p⟩ := read _ ii
  exact (map_at ym ya).symm ▸ (map_at cm cb).symm ▸ p

end IU13B1.Large
