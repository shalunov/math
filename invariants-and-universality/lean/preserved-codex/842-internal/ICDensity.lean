import ICDensityBounds
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k m n f g p q u v t s r A B C X Y L K M R : V}

variable {κ D P T U W : V}
noncomputable section
namespace ZF
variable (h : ZF z w)
include h

/-- A directed increase really adds the raw measure times an indicator
of an inverse image. On a scheduled step the added measure is already
scaled by the reciprocal of a positive internal natural. -/
theorem simpleDensity (ad : AD w) (cantor : ∀ x, e x C ↔ sub x w)
    (fq : fn q (members C) (members Y)) (ok : fits z w C q κ L)
    (lM : law z w (allY C) M) (inc : increase z w C Y q κ L M R) :
    ∃ a A, sub a Y ∧ inverseImage q a A ∧
      ∀ b, sub b C → mass h R b = mass h L b + mass h M (h.meetSet b A) := by
  obtain ⟨D,pD,sR⟩ := inc
  have lb (n : V) (nd : e n D) := ((pD _).mp nd).1.1
  have lR := sR.1
  have ld : e L D := (pD _).mpr (h.baseSlice ok lM)
  have val {b : V} (bc : sub b C) := sR.2 _ _ (h.atMass lR bc)
  have le {n : V} (nd : e n D) (b : V) (bc : sub b C) :=
    h.leSup (lb _ nd) nd bc _ (val bc)
  obtain ⟨W,lW,pW⟩ := h.sumLaw ok.1 lM
  have rw' (b : V) (bc : sub b C) : mass h R b ≤ mass h W b := by
    apply h.supLe lb _ _ (val bc)
    intro n nd
    obtain ⟨_,_,_,_,_,sn⟩ := (pD _).mp nd
    rw [(h.sliceIff ok.1 lM (lb _ nd)).mp sn _ bc,pW _ bc]
    exact add_le_add le_rfl (h.massMono lM (h.meetLeft _ _) bc)
  obtain ⟨T,lT,pT⟩ := h.sumLaw lR lR
  obtain ⟨U,lU,pU⟩ := h.sumLaw ok.1 lW
  obtain ⟨a,ay,ha⟩ := h.rawDensityHahn ad cantor fq lT lU
  obtain ⟨A,ia⟩ := h.inverseExists fq a
  have ac := invSub fq ia
  have inside : mass h W A ≤ mass h R A := by
    apply le_of_add_le_add_left (a := mass h R A)
    apply h.supAddLe lb ⟨L,ld⟩ _ _ _ (val ac)
    intro n nd
    obtain ⟨_,b,B,_,ib,sn⟩ := (pD _).mp nd
    have ln := lb n nd
    have ic := (h.meetLeft A B).trans ac
    have oc := (h.remSub A B).trans ac
    have pos := (ha _ _ ((h.remSub a b).trans ay) (h.invRemove fq ia ib)).1 (h.remSub _ _)
    rw [pU _ oc,pT _ oc] at pos
    rw [← h.cutAlong ln ac B,← h.cutAlong lW ac B,← h.cutAlong lR ac B,add_add_add_comm,
      add_add_add_comm (mass h R (h.meetSet A B)) _ _ _]
    apply add_le_add
    · have ew : mass h W (h.meetSet A B) = mass h n (h.meetSet A B) :=
        (pW _ ic).trans (h.sliceInside ok.1 lM ln sn ac).symm
      rw [ew]
      exact add_le_add (le nd _ ic) (le nd _ ic)
    · rw [h.sliceOutside ok lM ln sn ac]
      exact pos
  have outside : mass h R (h.remove C A) ≤ mass h L (h.remove C A) := by
    have nc := h.remSub C A
    apply h.supLe lb _ _ (val nc)
    intro n nd
    obtain ⟨_,b,B,by',ib,sn⟩ := (pD _).mp nd
    have ln := lb n nd
    have xc := (h.meetLeft (h.remove C A) B).trans nc
    have yt := (h.meetRight (h.remove Y a) b).trans by'
    have iy := h.invMeet fq (h.invRemove fq (invFull fq) ia) ib
    have neg := (ha _ _ yt iy).2 (fun i t => ((h.remDef _ _ _).mp (h.meetLeft _ _ _ t)).2)
    rw [pT _ xc,pU _ xc, pW _ xc,← h.sliceInside ok.1 lM ln sn nc] at neg
    rw [← h.cutAlong ln nc B,← h.cutAlong ok.1 nc B,h.sliceOutside ok lM ln sn nc]
    exact add_le_add (le_of_add_le_add_right
      ((add_le_add (le nd _ xc) (le nd _ xc)).trans neg)) le_rfl
  refine ⟨a,A,ay,ia,?_⟩
  intro b bc
  have ic := (h.meetLeft b A).trans bc
  have oc := (h.remSub b A).trans bc
  have ii := le_antisymm (rw' _ ic) (h.subMassBound lR lW rw' ac (h.meetRight b A) inside)
  have os : sub (h.remove b A) (h.remove C A) :=
    fun _ t => (h.remDef _ _ _).mpr (((h.remDef _ _ _).mp t).imp_left (bc _))
  have oo := le_antisymm (h.subMassBound ok.1 lR (le ld) (h.remSub C A) os outside) (le ld _ oc)
  rw [← h.cutAlong lR bc A,ii,oo,pW _ ic,← h.cutAlong ok.1 bc A,add_right_comm]
end ZF
end
end IU842
