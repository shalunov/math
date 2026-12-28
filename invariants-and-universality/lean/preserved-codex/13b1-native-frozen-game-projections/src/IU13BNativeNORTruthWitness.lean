import IU13BNativeNORCodebook

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000

namespace IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Wadge

variable {M : ZFCModel.{0}}
variable {A I z B D L K t R f F b : M.obj}

/-- Input and branch witnesses are selected from actual coded sets and
actual NOR evaluations, not from a metatheoretic sequence. -/
private def Offer (M : ZFCModel.{0}) (A I z B D L K t F x v : M.obj) :=
  (M.mem x F ∧ v = z) ∨ ¬M.mem x F ∧
    ((∃ n, M.mem n t ∧ M.atPair K x n ∧ M.atPair B n v) ∨
      ∃ y j, M.mem y A ∧ M.atPair L x y ∧ M.mem y F ∧ M.atPair I y j ∧ M.atPair D j v)

private def SlotOffer (M : ZFCModel.{0}) (A I z B D L K t F n v : M.obj) :=
  (∃ x, M.mem x A ∧ M.atPair I x n ∧ Offer M A I z B D L K t F x v) ∨
    (¬∃ x, M.mem x A ∧ M.atPair I x n) ∧ v = z

variable (c : Codebook M A I z B D)
include c

private theorem offer_zero {x u : M.obj} (o : Offer M A I z B D L K t F x u) :
    u = z ↔ M.mem x F := by
  rcases o with ⟨yes,e⟩|⟨no,neg⟩
  · exact iff_of_true e yes
  refine iff_of_false ?_ no
  rcases neg with ⟨i,_,_,e⟩|⟨_,j,_,_,_,_,e⟩
  · exact (map_at c.bits e) ▸ c.bitNeg _ (pair_domain c.bits e).1
  · exact (map_at c.children e) ▸ c.childNeg _ (pair_domain c.children e).1

/-- One full internal Baire certificate for the original solved
truth set, with exact true-node readback and a finite witness for
every false node. -/
theorem actual_certificate_of_settled (tr : real M t) (old : Settled M A L K t A F) :
    ∃ b, M.Map b M.omega M.omega ∧ Valid M A L K I z B D t b ∧
      ∀ x, M.mem x A → (Read M I b x z ↔ M.mem x F) := by
  have offer (x : M.obj) (hx : M.mem x A) : ∃ v, M.mem v M.omega ∧ Offer M A I z B D L K t F x v := by
    by_cases h : M.mem x F
    · exact ⟨_,c.zeroNat,.inl ⟨h,rfl⟩⟩
    have bad : ¬ Dark M A L K t F x := fun d => h ((old.2 _ hx).mpr d)
    unfold Dark at bad
    rcases not_and_or.mp bad with j|j
    · obtain ⟨n,nt,nX⟩ := not_not.mp j
      have nn := (M.laws.power_spec _ _).mp tr _ nt
      exact ⟨_,(c.bits.2 _ nn).1,.inr ⟨h,.inl ⟨_,nt,nX,(c.bits.2 _ nn).2⟩⟩⟩
    · obtain ⟨y,yA,xy,yF⟩ := not_not.mp j
      have hi := c.idx.2 _ yA
      exact ⟨_,(c.children.2 _ hi.1).1,.inr ⟨h,.inr ⟨_,_,yA,xy,yF,hi.2,(c.children.2 _ hi.1).2⟩⟩⟩
  obtain ⟨_,re⟩ := M.relate M.omega M.omega
    (push A (push I (push z (push B (push D (push L (push K (push t (M.env F)))))))))
    (fun s => SlotOffer M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10) (s 0) (s 1))
    (by unfold SlotOffer Offer; sets16410)
  change M.Rel M.omega M.omega _ (SlotOffer M A I z B D L K t F) at re
  obtain ⟨b,bm,fill⟩ := select re (fun n _ => by
    by_cases used : ∃ x, M.mem x A ∧ M.atPair I x n
    · obtain ⟨x,hx,ix⟩ := used
      obtain ⟨u,uu,g⟩ := offer x hx
      exact ⟨u,uu,.inl ⟨x,hx,ix,g⟩⟩
    · exact ⟨_,c.zeroNat,.inr ⟨used,rfl⟩⟩)
  have decoded (x : M.obj) (hx : M.mem x A) : Offer M A I z B D L K t F x (M.app b (M.app I x)) := by
    have w := c.idx.2 _ hx
    rcases fill _ w.1 with ⟨y,hy,p,of⟩|⟨no,_⟩
    · have e : y = x := c.idxInj _ _ hy hx (map_at c.idx p)
      exact e ▸ of
    · exact (no ⟨x,hx,w.2⟩).elim
  have reads (x : M.obj) (hx : M.mem x A) : Read M I b x z ↔ M.mem x F :=
    (read_at c bm hx).trans (offer_zero c (decoded _ hx))
  refine ⟨b,bm,?_ ,reads⟩
  intro x hx u ru
  have e := (read_at c bm hx).mp ru
  have offerHere := e ▸ decoded x hx
  constructor
  · intro uz
    have sx := (offer_zero c offerHere).mp uz
    obtain ⟨noBit,noChild⟩ := (old.2 _ hx).mp sx
    exact ⟨noBit,fun ⟨y,hy,xy,yes⟩ => noChild ⟨_,hy,xy,(reads _ hy).mp yes⟩⟩
  · intro nz
    rcases offerHere with ⟨_,e⟩|⟨_,oc⟩
    · exact (nz e).elim
    rcases oc with left|⟨y,j,hy,xy,hf,hyj,dj⟩
    · exact .inl left
    · exact .inr ⟨y,j,hy,xy,hyj,dj,(reads _ hy).mpr hf⟩

/-- A valid certificate determines the actual original settled
truth set, and hence has the exact original Lit read at every node. -/
theorem actual_certificate_reads_lit
    (w : Circuit M A L R f) (bm : M.Map b M.omega M.omega) (valid : Valid M A L K I z B D t b) :
    ∀ x, M.mem x A → (Read M I b x z ↔ Lit M A L K t x) := by
  obtain ⟨U,h⟩ := M.cut A (push I (push b (M.env z)))
    (fun s => Read M (s 1) (s 2) (s 0) (s 3)) (by unfold Read; sets16410)
  change ∀ x, M.mem x U ↔ M.mem x A ∧ Read M I b x z at h
  have settled : Settled M A L K t A U := by
    refine ⟨⟨fun _ hx => hx,fun _ _ _ hy _ => hy⟩,?_⟩
    intro x hx
    constructor
    · intro u
      obtain ⟨bit,child⟩ := ((valid _ hx _ ((h _).mp u).2).1 rfl)
      exact ⟨bit,fun ⟨y,yA,xy,yes⟩ => child ⟨_,yA,xy,((h _).mp yes).2⟩⟩
    · intro dark
      have rd : Read M I b x (M.app b (M.app I x)) := (read_at c bm hx).mpr rfl
      by_cases eq : M.app b (M.app I x) = z
      · exact (h _).mpr ⟨hx,(read_at c bm hx).mpr eq⟩
      rcases (valid _ hx _ rd).2 eq with ⟨n,nt,hit,_⟩|⟨y,_,yA,xy,_,_,yes⟩
      · exact (dark.1 ⟨n,nt,hit⟩).elim
      · exact (dark.2 ⟨y,yA,xy,(h _).mpr ⟨yA,yes⟩⟩).elim
  intro x hx
  constructor
  · intro yes
    exact ⟨A,U,settled,hx,(h _).mpr ⟨hx,yes⟩⟩
  · rintro ⟨T,U',truth,hT,yes⟩
    exact ((h _).mp ((together w truth settled hT hx).mp yes)).2

end IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
