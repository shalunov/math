import IU4102AllPrefixUpper
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

theorem descendRawUpper (H : ZF V) {w a L C E Q X Y B F' p G : V}
    (ha : ord a) (pa : ¬ void a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (qp : LabelQuotient X Y a F' p) (cp : PrefixUpperCode X C E B a G)
    (same : ∀ D U, TopAgreement F' a D U ↔ ∀ i, i ∈ a → EvaluatedMatch B E i D U) :
    emb (el Y) (row Q a) := by
  obtain ⟨q,gq,_,eq,_⟩ := quotientMap H tw lad ha (.inr rfl) pa
  obtain ⟨m,gm,em⟩ := chain H cp.1 gq
  have ker (D U : V) (DX : D ∈ X) (UX : U ∈ X) : kernel m D U ↔ kernel p D U := by
    obtain ⟨x,dx⟩ := total cp.1 DX
    obtain ⟨y,uy⟩ := total cp.1 UX
    have forward : kernel m D U ↔ kernel q x y := by
      constructor
      · rintro ⟨Z,dZ,uZ⟩
        obtain ⟨x',dx',xz⟩ := (em D Z).mp dZ
        obtain ⟨y',uy',yz⟩ := (em U Z).mp uZ
        exact ⟨Z,(unique cp.1 dx' dx) ▸ xz,(unique cp.1 uy' uy) ▸ yz⟩
      · rintro ⟨Z,xz,yz⟩
        exact ⟨Z,(em D Z).mpr ⟨x,dx,xz⟩,(em U Z).mpr ⟨y,uy,yz⟩⟩
    exact forward.trans ((eq x y (typed cp.1 dx).2 (typed cp.1 uy).2).trans
      ((cp.2 D U x y dx uy).trans ((same D U).symm.trans (qp.2.2 D U DX UX).symm)))
  obtain ⟨e,ge,ee⟩ := descend H ⟨Y,fun _ => Iff.rfl⟩ qp.1 qp.2.1 gm (by
    intro D U h
    obtain ⟨Z,dZ,uZ⟩ := h
    exact (ker D U (typed qp.1 dZ).1 (typed qp.1 uZ).1).mpr ⟨Z,dZ,uZ⟩)
  refine ⟨e,ge,?_⟩
  intro Z V' q' zq vq
  obtain ⟨D,dZ,df⟩ := (ee Z q').mp zq
  obtain ⟨U,uV,uf⟩ := (ee V' q').mp vq
  exact (kerEq qp.1 dZ uV).mp ((ker D U (typed qp.1 dZ).1 (typed qp.1 uV).1).mp ⟨q',df,uf⟩)

/-- The arbitrary-height upper comparison of the whole addressed
quotient with Q_a, with every raw prefix compared inside the same
canonical code tower. It uses no anchored lower embedding or interval
or simultaneous-AD hypothesis. -/
theorem actualUpperUniverse (H : ZF V) {w a : V} (hw : omega w) (ad : AD w)
    (ha : ord a) (pa : ¬ void a) (cnt : emb (el a) (el w)) :
    ∃ L C E Q W P X A G K M B F' R Y p,
      ladder w a L ∧ SpacedLadders w a L ∧ tower w a L C E Q ∧ RawAddressLayout w a L W P ∧
      (∀ D, D ∈ X ↔ RawAddressData w a D) ∧ fam B (el X) ∧
      (∀ D J, val B D J ↔ D ∈ X ∧ RawEvaluation w C a L W A G K M P D J) ∧
      RankLabels X a F' ∧ fam R (el a) ∧ LabelQuotient X Y a F' p ∧
      (∀ z, z ∈ Y ↔ cls (el X) (meet R a) z) ∧
      (∀ u, le u a → ∃ F'', PrefixUpperCode X C E B u F'') ∧ emb (el Y) (row Q a) := by
  obtain ⟨L,l,sp,z,_,zz,tr⟩ := actualSpacedLadders H hw ha cnt
  have dom := allTripleOmegaSlots H hw ha l zz tr
  obtain ⟨C,E,Q,tw⟩ := towerExists H hw ha l
  obtain ⟨W,w'⟩ := actualPhysicalWordBank H hw ad ha l sp
  obtain ⟨P,lay,_⟩ := actualLayoutFromSpacedWords H hw ha l sp w'
  obtain ⟨X,A,G,K,M,B,F',R,Y,p,hX,hb,eb,hf,ef,hR,hp,_,ey,_⟩ :=
    actualEvaluatedRawQuotient H hw ha l tw lay
  have mapsAll := actualAllPrefixUpperMaps H hw ha l tw dom cnt hb (by
    intro D J h
    have ev := ((eb D J).mp h).2
    exact ⟨ev.1,fun i f v => (ev.2 i f (typed ev.1 v).1 v).choose_spec.2.1⟩)
  obtain ⟨Top,pt⟩ := mapsAll a (.inr rfl)
  have e := descendRawUpper H ha pa l tw hp pt (fun D U => forall_congr' fun i =>
    imp_congr_right fun ia => computedAgreement H ha l tw eb hf ef ia (D := D) (U := U))
  exact ⟨L,C,E,Q,W,P,X,A,G,K,M,B,F',R,Y,p,l,sp,tw,lay,hX,hb,eb,hf,hR,hp,ey,mapsAll,e⟩

end IU4102.Native
