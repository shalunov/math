import RelayLimitRelationStockNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.InternalTree.SyntaxAll
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem actual_limit_tuple_stocks {n L U A : M.obj}
    (lm : M.Map L M.omega U) (ac : ∀ i, M.mem i M.omega → M.sub (M.app L i) A) :
    ∃ K V W, M.Map K M.omega V ∧
      (∀ i, M.mem i M.omega → codes M n (M.app L i) (M.app K i)) ∧
      ∀ i, M.mem i M.omega → M.sub (M.app K i) W := by
  obtain ⟨B,b⟩ := M.cartesian n A
  let W := M.power B
  let V := M.power W
  obtain ⟨R,r⟩ := M.relate M.omega V (push L (M.env n))
    (fun q => ∃ X, M.atPair (q 2) (q 0) X ∧ codes M (q 3) X (q 1))
    (by
      have form : Uniform (fun M q => ∃ X, M.atPair (q 5) (q 0) X ∧ codes M (q 6) X (q 1)) := by
        repeat first | apply codes_form | apply SyntaxAll.entryF | apply con | apply exF
      obtain ⟨f,h⟩ := form
      exact ⟨f,h M⟩)
  change M.Rel M.omega V R (fun i X => ∃ D, M.atPair L i D ∧ codes M n D X) at r
  obtain ⟨K,km,read⟩ := select r (by
    intro i iw
    obtain ⟨X,x⟩ := M.map_space n (M.app L i)
    have y : M.sub X W := by
      intro y yx
      have ym := (x _).mp yx
      exact (M.laws.power_spec _ _).mpr (fun p pp => by
        obtain ⟨a,c,an,cl,rfl⟩ := (LevyGraph.of_map ym).1 _ pp
        exact (b _).mpr ⟨a,c,an,ac _ iw _ cl,rfl⟩)
    exact ⟨X,(M.laws.power_spec _ _).mpr y,_,(lm.2 _ iw).2,x⟩)
  refine ⟨K,V,W,km,?_,fun i iw => (M.laws.power_spec _ _).mp (km.2 _ iw).1⟩
  intro i iw
  obtain ⟨D,iD,xx⟩ := read _ iw
  rwa [← map_at lm iD] at xx

theorem actual_model_map_values {n A T j s : M.obj} (jm : M.Map j A T) (sm : M.Map s n A) :
    ∃ t, M.Map t n T ∧ ∀ i, M.mem i n → M.app t i = M.app j (M.app s i) := by
  obtain ⟨R,r⟩ := M.relate n T (push s (M.env j))
    (fun p => ∃ a, M.atPair (p 2) (p 0) a ∧ M.atPair (p 3) a (p 1)) (by sets16410)
  change M.Rel n T R (fun i y => ∃ a, M.atPair s i a ∧ M.atPair j a y) at r
  obtain ⟨t,tm,read⟩ := select r (fun i ii => ⟨_,(jm.2 _ (sm.2 _ ii).1).1,_,(sm.2 _ ii).2,
    (jm.2 _ (sm.2 _ ii).1).2⟩)
  refine ⟨t,tm,?_⟩
  intro i ii
  obtain ⟨a,ia,at'⟩ := read _ ii
  exact (map_at jm at').symm.trans (congrArg (M.app j) (map_at sm ia).symm)

end IU13B2.Dyadic.InternalTree.Loom
