import ICSupLaw
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k m n f g p q u v t s r A B C X Y L K M R : V}

def fits (z w C q κ L : V) := law z w (allY C) L ∧
  ∀ a A r s, inverseImage q a A → G κ a r → G L A s → sub s r
def sliced (z w L M A R : V) := ∀ b r s t, G L b r → G R b s →
  (∃ u, (∀ i, e i u ↔ e i b ∧ e i A) ∧ G M u t) → plus z w r t s
def sliceFamily (z w C Y q κ L M R : V) := fits z w C q κ R ∧
  ∃ a A, sub a Y ∧ inverseImage q a A ∧ sliced z w L M A R
def increase (z w C Y q κ L M R : V) :=
  ∃ B, (∀ r, e r B ↔ sliceFamily z w C Y q κ L M r) ∧ lawSup z w C B R
variable {κ : V}
noncomputable section
namespace ZF
variable (h : ZF z w)
include h

theorem allowIff (fq : fn q (members C) (members Y)) (pk : law z w (allY Y) κ)
    (lL : law z w (allY C) L) : fits z w C q κ L ↔
    ∀ a A, sub a Y → inverseImage q a A → mass h L A ≤ mass h κ a := by
  refine ⟨fun p _ _ ay ab => p.2 _ _ _ _ ab (h.atMass pk ay) (h.atMass lL (invSub fq ab)),?_⟩
  intro bd
  refine ⟨lL,?_⟩
  intro a b r s ab ar bs
  rw [← h.valMass pk ar,← h.valMass lL bs]
  exact bd _ _ (pk.1.typed ar).1 ab

theorem allowedLift (fq : fn q (members C) (members Y)) (pk : law z w (allY Y) κ)
    (lm : law z w (allY Y) m) (lt : lifted z w C Y q m L) :
    fits z w C q κ L ↔ leM m κ := by
  rw [h.allowIff fq pk lt.1,h.massLe lm pk]
  constructor
  · intro t a ay
    obtain ⟨A,ab⟩ := h.inverseExists fq a
    rw [← (h.liftedIff fq lm lt.1).mp lt _ _ ay ab]
    exact t _ _ ay ab
  · intro t a A ay ab
    rw [(h.liftedIff fq lm lt.1).mp lt _ _ ay ab]
    exact t a ay

theorem supAllowed (fq : fn q (members C) (members Y)) (pk : law z w (allY Y) κ)
    (ok : ∀ m, e m B → fits z w C q κ m) (ne : ∃ m, e m B)
    (dir : ∀ m n, e m B → e n B → ∃ p, e p B ∧ leM m p ∧ leM n p) :
    ∃ m, lawSup z w C B m ∧ fits z w C q κ m := by
  have l := fun m mb => (ok m mb).1
  have bd (m : V) (mb : e m B) := (h.allowIff fq pk (l m mb)).mp (ok m mb)
  obtain ⟨m,sm⟩ := h.supLaws l (mass h κ Y) (fun m mb => bd m mb _ _ (.refl _) (invFull fq))
    ne dir
  exact ⟨m,sm,(h.allowIff fq pk sm.1).mpr fun _ _ ay ab =>
    h.supLe l _ _ (sm.2 _ _ (h.atMass sm.1 (invSub fq ab))) fun n nb => bd n nb _ _ ay ab⟩

theorem sliceIff (lL : law z w (allY C) L) (lM : law z w (allY C) M)
    (lR : law z w (allY C) R) : sliced z w L M A R ↔
    ∀ b, sub b C → mass h R b = mass h L b + mass h M (h.meetSet b A) := by
  constructor
  · intro s b bc
    exact Mass.ext (h.plusUnique (s _ _ _ _ (h.atMass lL bc) (h.atMass lR bc)
      ⟨_,h.meetDef _ _,h.atMass lM ((h.meetLeft _ _).trans bc)⟩) (Mass.sum _ _))
  · rintro p b r s t br bs ⟨u,d,ut⟩
    have eq : u = h.meetSet b A := h.ext fun i => (d i).trans (h.meetDef _ _ _).symm
    subst u
    rw [← h.valMass lL br,← h.valMass lM ut,← h.valMass lR bs,p b (lL.1.typed br).1]
    exact Mass.sum _ _

theorem sliceExists (lL : law z w (allY C) L) (lM : law z w (allY C) M)
    (ac : sub A C) : ∃ R, law z w (allY C) R ∧ sliced z w L M A R := by
  obtain ⟨m,lm,pm⟩ := h.restrictLaw lM ac
  obtain ⟨R,lR,pR⟩ := h.sumLaw lL lm
  exact ⟨R,lR,(h.sliceIff lL lM lR).mpr fun b bc => by rw [pR _ bc,pm _ bc]⟩

theorem invMeet (fq : fn q (members C) (members Y)) (ab : inverseImage q a A)
    (bb : inverseImage q b B) :
    inverseImage q (h.meetSet a b) (h.meetSet A B) := by
  intro i
  rw [h.meetDef,ab,bb]
  constructor
  · rintro ⟨⟨u,iu,ua⟩,v,iv,vb⟩
    exact ⟨u,iu,(h.meetDef _ _ _).mpr ⟨ua,fq.unique iv iu (fq.typed iu).1 ▸ vb⟩⟩
  · rintro ⟨u,iu,p⟩
    exact ⟨⟨u,iu,h.meetLeft _ _ _ p⟩,u,iu,h.meetRight _ _ _ p⟩

theorem sliceAllowedIff (fq : fn q (members C) (members Y)) (pk : law z w (allY Y) κ)
    (ok : fits z w C q κ L) (lM : law z w (allY C) M)
    (lR : law z w (allY C) R) (s : sliced z w L M A R) (ia : inverseImage q a A)
    (ay : sub a Y) :
    fits z w C q κ R ↔ ∀ b B, sub b a → inverseImage q b B →
      mass h L B + mass h M B ≤ mass h κ b := by
  have eq := (h.sliceIff ok.1 lM lR).mp s
  rw [h.allowIff fq pk lR]
  constructor
  · intro u b B ba ib
    have t := u _ _ (ba.trans ay) ib
    have r : h.meetSet B A = B := by
      apply h.ext
      intro x
      rw [h.meetDef]
      refine and_iff_left_of_imp ?_
      intro xb
      obtain ⟨y,xy,yb⟩ := (ib _).mp xb
      exact (ia _).mpr ⟨y,xy,ba _ yb⟩
    rwa [eq _ (invSub fq ib),r] at t
  · intro u b B by' ib
    have ic := h.invMeet fq ib ia
    have c := u _ _ (h.meetRight b a) ic
    have id' : inverseImage q (h.remove b a) (h.remove B A) := by
      intro x
      rw [h.remDef,ib,ia]
      constructor
      · rintro ⟨⟨y,xy,yb⟩,no⟩
        exact ⟨y,xy,(h.remDef _ _ _).mpr ⟨yb,fun ya => no ⟨y,xy,ya⟩⟩⟩
      · rintro ⟨y,xy,t⟩
        obtain ⟨yb,ny⟩ := (h.remDef _ _ _).mp t
        exact ⟨⟨y,xy,yb⟩,fun ⟨v,xv,va⟩ => ny (fq.unique xv xy (fq.typed xy).1 ▸ va)⟩
    have d := (h.allowIff fq pk ok.1).mp ok _ _ ((h.remSub _ _).trans by') id'
    rw [eq _ (invSub fq ib),← h.cutAlong pk by' a,← h.cutAlong ok.1 (invSub fq ib) A,
      add_right_comm]
    exact add_le_add c d
end ZF
end
end IU842
