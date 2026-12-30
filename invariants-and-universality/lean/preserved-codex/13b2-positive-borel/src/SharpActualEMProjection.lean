import SharpActualEMLiteralRows

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

/-- Every root of this particular record has the equality mask. The
left and right tables are constant 0 and 1 on internal omega. Every
other table is empty, so the constant zero rank is legal. -/
private theorem projection_tables (G : SharpEMDecoder V) :
    ∃ e k, V.Map e V.omega (V.power G.P) ∧ V.Map k V.omega V.omega ∧
      (∀ n, V.mem n V.omega → V.app k n = V.empty) ∧
      sharpParserRanks V (sharpChildrenTags V) e k ∧
      sharpCodeGrammar V V.omega (sharpLiteralMasks V) e ∧
      ∀ t i j, sharpTagAt V e t i j ↔ V.mem i V.omega ∧ j = t ∧
        (t = V.empty ∨ t = V.succ V.empty) := by
  have zero := V.laws.infinity.1.1
  have one := V.laws.infinity.1.2 _ zero
  obtain ⟨J,jr⟩ := V.relate V.omega (V.power G.P)
    (push V.omega (push V.empty (V.env (V.succ V.empty))))
    (fun s => ∀ i j, V.atPair (s 1) i j ↔
      V.mem i (s 2) ∧ j = s 0 ∧ (s 0 = s 3 ∨ s 0 = s 4)) (by int16410)
  change V.Rel V.omega (V.power G.P) J (fun t L => ∀ i j, V.atPair L i j ↔
    V.mem i V.omega ∧ j = t ∧ (t = V.empty ∨ t = V.succ V.empty)) at jr
  obtain ⟨e,em,er⟩ := select jr (fun t tn => by
    obtain ⟨L,lr⟩ := V.cut G.P (push t (push V.empty (V.env (V.succ V.empty))))
      (fun s => ∃ i, s 0 = V.ordered i (s 1) ∧ (s 1 = s 2 ∨ s 1 = s 3)) (by int16410)
    change ∀ p, V.mem p L ↔ V.mem p G.P ∧ ∃ i, p = V.ordered i t ∧
      (t = V.empty ∨ t = V.succ V.empty) at lr
    refine ⟨L,(V.laws.power_spec _ _).mpr (fun _ h => ((lr _).mp h).1),fun i j => ?_⟩
    constructor
    · intro h
      obtain ⟨p,_,eq,mask⟩ := (lr _).mp h
      obtain ⟨_,_,inn,_,e'⟩ := (G.literal.1 _).mp p
      exact ⟨(ordered_inj (M := V) e').1.symm ▸ inn,(ordered_inj (M := V) eq).2,mask⟩
    · rintro ⟨inn,rfl,mask⟩
      exact (lr _).mpr ⟨(G.literal.1 _).mpr ⟨_,_,inn,tn,rfl⟩,_,rfl,mask⟩)
  have parse (t i j : V.obj) : sharpTagAt V e t i j ↔ V.mem i V.omega ∧ j = t ∧
      (t = V.empty ∨ t = V.succ V.empty) := by
    constructor
    · rintro ⟨a,ta,ij⟩
      rw [← map_at em ta] at ij
      exact (er _ (pair_domain em ta).1 _ _).mp ij
    · intro h
      have tn : V.mem t V.omega := h.2.2.elim (fun q => q.symm ▸ zero) (fun q => q.symm ▸ one)
      exact ⟨_,(em.2 _ tn).2,(er _ tn _ _).mpr h⟩
  obtain ⟨k,kr⟩ := V.relate V.omega V.omega (V.env V.empty) (fun s => s 1 = s 2) (by int16410)
  change V.Rel V.omega V.omega k (fun _ y => y = V.empty) at kr
  obtain ⟨km,krd⟩ := kr.map (fun _ _ => ⟨_,zero,rfl,fun _ _ h => h⟩)
  have natural (n : Nat) : V.mem (sharpTag V n) V.omega := by
    induction n with
    | zero => exact zero
    | succ _ ih => exact V.laws.infinity.1.2 _ ih
  have no (n : Nat) : ¬ (sharpTag V (n+2) = V.empty ∨ sharpTag V (n+2) = V.succ V.empty) :=
    fun h => h.elim (V.succ_ne _) (fun q => V.succ_ne _ (V.succ_inj (natural (n+1)) zero q))
  have mask : V.mem (V.pair V.empty (V.succ V.empty)) (sharpLiteralMasks V) := by
    unfold sharpLiteralMasks
    exact (V.laws.union_spec _ _).mpr ⟨_,(V.laws.union_spec _ _).mpr
      ⟨_,(V.laws.pair_spec _ _ _).mpr (.inl rfl),(V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩,
      (V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩
  refine ⟨e,k,em,km,krd,?_,⟨?_,?_⟩,parse⟩
  · intro t i j _ _ tc tag _ _
    have bad := ((parse _ _ _).mp tag).2.2
    obtain ⟨L,hL,tl⟩ := (V.laws.union_spec _ _).mp tc
    rcases (V.laws.pair_spec _ _ _).mp hL with rfl|rfl
    · rcases (V.laws.pair_spec _ _ _).mp tl with rfl|rfl
      · exact (no 3 bad).elim
      · exact (no 4 bad).elim
    · rcases (V.laws.pair_spec _ _ _).mp tl with rfl|rfl <;> exact (no 5 bad).elim
  · intro t i j l _ h h'
    exact ((parse _ _ _).mp h).2.1.trans ((parse _ _ _).mp h').2.1.symm
  · intro i inn
    refine ⟨_,mask,fun t _ => ?_⟩
    rw [V.laws.pair_spec]
    exact ⟨fun ⟨_,p⟩ => ((parse _ _ _).mp p).2.2,
      fun h => ⟨t,(parse _ _ _).mpr ⟨inn,rfl,h⟩⟩⟩

/-- The very same root-zero code projects operand zero in every actual
terminal graph of G, irrespective of the carrier and its mark. -/
theorem sharp_actual_em_projection (G : SharpEMDecoder V) :
    ∃ c, V.mem c G.C ∧ ∀ U A E D I S R W, SharpEMReads G U A E D I S R W →
      ∀ g x, V.Map g V.omega U → V.mem x U →
        (V.atPair R (V.ordered c g) x ↔ x = V.app g V.empty) := by
  obtain ⟨e,k,em,km,krd,ranks,grammar,parse⟩ := projection_tables G
  let c := V.ordered (V.ordered e k) V.empty
  have zero := V.laws.infinity.1.1
  have cc : V.mem c G.C := (G.literal.2.1 _).mpr ⟨e,k,_,em,km,zero,rfl,ranks,grammar⟩
  have atom {t L : V.obj} (rel : V.Rel G.C V.omega L (sharpRootRead V t)) (j : V.obj) :
      V.atPair L c j ↔ j = t ∧ (t = V.empty ∨ t = V.succ V.empty) := by
    constructor
    · intro h
      obtain ⟨_,_,_,jn,eq⟩ := rel.1 _ h
      have natj : V.mem j V.omega := (ordered_inj (M := V) eq).2.symm ▸ jn
      obtain ⟨u,v,i,_,rfl,p,rd⟩ := (rel.2 _ _ cc natj).mp h
      obtain ⟨uv,ii⟩ := ordered_inj (M := V) p
      obtain ⟨eu,kv⟩ := ordered_inj (M := V) uv
      subst u v i
      exact ((parse _ _ _).mp rd).2
    · rintro ⟨rfl,mask⟩
      have jn : V.mem j V.omega := mask.elim (fun h => h.symm ▸ zero)
        (fun h => h.symm ▸ V.laws.infinity.1.2 _ zero)
      exact (rel.2 _ _ cc jn).mpr ⟨e,k,_,_,rfl,rfl,(parse _ _ _).mpr ⟨zero,rfl,mask⟩⟩
  have child {t L : V.obj} (rel : V.Rel G.C G.C L (sharpChildRead V t))
      (tc : V.mem t (sharpChildrenTags V)) {d : V.obj} (dc : V.mem d G.C)
      (h : V.atPair L c d) : False := by
    obtain ⟨u,v,i,j,_,rfl,p,_,rd⟩ := (rel.2 _ _ cc dc).mp h
    obtain ⟨uv,ii⟩ := ordered_inj (M := V) p
    obtain ⟨eu,kv⟩ := ordered_inj (M := V) uv
    subst u v i
    have jn : V.mem j V.omega := by
      obtain ⟨_,rfl,mask⟩ := (parse _ _ _).mp rd
      exact mask.elim (fun h => h.symm ▸ zero) (fun h => h.symm ▸ V.laws.infinity.1.2 _ zero)
    have bad := ranks _ _ _ _ _ tc rd (km.2 _ zero).2 (km.2 _ jn).2
    rw [krd _ jn,krd _ zero] at bad
    exact IU16410.not_self V _ bad
  obtain ⟨_,_,el,er,ml,_,mk,fl,_,body⟩ := G.literal
  have natural (n : Nat) : V.mem (sharpTag V n) V.omega := by
    induction n with
    | zero => exact zero
    | succ _ ih => exact V.laws.infinity.1.2 _ ih
  have no (n : Nat) : ¬ (sharpTag V (n+2) = V.empty ∨ sharpTag V (n+2) = V.succ V.empty) :=
    fun h => h.elim (V.succ_ne _) (fun q => V.succ_ne _ (V.succ_inj (natural (n+1)) zero q))
  have left := (atom el V.empty).mpr ⟨rfl,.inl rfl⟩
  have right := (atom er (V.succ V.empty)).mpr ⟨rfl,.inr rfl⟩
  refine ⟨c,cc,?_⟩
  intro U A E D I S R W reads g x gm xu
  rw [reads.inst _ _ _ cc gm xu]
  constructor
  · rintro ⟨b,bm,pu,bs⟩
    rcases (reads.step c b cc bm).mp bs with a|⟨d,_,dc,_,fd,_⟩|⟨⟨d,dc,bd⟩,_⟩
    · rcases a with ⟨i,j,y,li,rj,iy,jy⟩|⟨i,_,_,_,mi,_⟩|⟨i,_,mi,_⟩
      · have i0 : i = V.empty := ((atom el _).mp li).1
        have j1 : j = V.succ V.empty := ((atom er _).mp rj).1
        subst i j
        have sh := pu.2 _ _ _ zero rfl (gm.2 _ zero).2
        exact (map_at bm pu.1).symm.trans ((map_at bm iy).trans
          ((map_at bm jy).symm.trans (map_at bm sh)))
      · exact (no 0 ((atom ml _).mp mi).2).elim
      · exact (no 2 ((atom mk _).mp mi).2).elim
    · exact (child fl (sharp_child_tags V).1 dc fd).elim
    · exact (child body (sharp_child_tags V).2.2 dc bd).elim
  · intro eq
    obtain ⟨b,bm,pu⟩ := sharp_assignment_push_exists xu gm
    have sh := pu.2 _ _ _ zero rfl (gm.2 _ zero).2
    rw [← eq] at sh
    exact ⟨b,bm,pu,(reads.step _ _ cc bm).mpr (.inl (.inl ⟨_,_,x,left,right,pu.1,sh⟩))⟩

end IU13B2.Dyadic.InternalTree.Loom
