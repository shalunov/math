import SignedValue16410

/-! Internal evaluation respects the actual cancellation stack and hence
the actual group multiplication. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000
namespace IU16410.DouchaMixed
open FreeWord ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}} {A α h E w y a n l r : M.obj}
variable {T : SignedGroupChart M A} {G : GroupCode M}

theorem WordEvaluator.empty (P : WordEvaluator T G h E) : M.app E T.group.id = G.id := by
  have u := T.group.unit_mem
  rw [T.identity] at u ⊢
  obtain ⟨k,K,_,v⟩ := P.read _ _ u
  obtain ⟨p,V,hit⟩ := (raw_word_value G M.laws.infinity.1.1 K).mp v
  exact (map_at V.map hit).symm.trans V.start

theorem WordEvaluator.extend (P : WordEvaluator T G h E)
    (L : M.mem (M.ordered n l) T.group.carrier)
    (R : M.mem (M.ordered (M.succ n) r) T.group.carrier)
    (pre : Prefix M l r) (last : M.atPair r n a) :
    M.app E (M.ordered (M.succ n) r) = G.prod (M.app E (M.ordered n l)) (M.app h a) := by
  obtain ⟨hn,F,_⟩ := code_read.mp ((T.word_iff _).mp L)
  obtain ⟨hs,H,_⟩ := code_read.mp ((T.word_iff _).mp R)
  obtain ⟨u,U,readU,x⟩ := P.read _ _ L
  obtain ⟨v,V,readV,y⟩ := P.read _ _ R
  have same : Prefix M u v := by
    intro i t hit
    have hi := (pair_domain U hit).1
    have his := (M.mem_succ _ _).mpr (.inl hi)
    have eq : M.app v i = t := by
      rw [readV _ his,map_at H (pre _ _ (F.2 i hi).2),← readU _ hi,map_at U hit]
    exact eq ▸ (V.2 _ his).2
  have top : M.atPair v n (M.app h a) := by
    have nh : M.mem n (M.succ n) := (M.mem_succ _ _).mpr (.inr rfl)
    have eq := readV n nh
    rw [map_at H last] at eq
    exact eq ▸ (V.2 _ nh).2
  have z := append_word_value (U := G) hn U V same top x
  obtain ⟨_,_,uniq⟩ := word_value_unique G hs V
  exact (uniq _ ((raw_word_value G hs V).mp y)).trans
    (uniq _ ((raw_word_value G hs V).mp z)).symm

theorem WordEvaluator.step (P : WordEvaluator T G h E)
    (cancel : ∀ b, M.mem b T.letters →
      G.prod (M.app h b) (M.app h (M.app T.opposite b)) = G.id)
    (hw : M.mem w T.group.carrier) (hy : M.mem y T.group.carrier)
    (st : Step M T.opposite w a y) :
    M.app E y = G.prod (M.app E w) (M.app h a) := by
  obtain ⟨n,l,j,r,rfl,rfl,st⟩ := st
  rcases st with ⟨rfl,pre,b,hit,opp⟩|⟨rfl,pre,hit,_⟩
  · have hb := (pair_domain T.signed.map opp).1
    have ha := (pair_domain T.signed.map opp).2
    have k := cancel b hb
    rw [map_at T.signed.map opp] at k
    rw [P.extend hy hw pre hit]
    have c := (P.graph.2 _ hy).1
    unfold GroupCode.prod at k ⊢
    rw [G.assoc _ _ _ c (P.letters.2 _ hb).1 (P.letters.2 _ ha).1,k,(G.unit_law _ c).2]
  exact P.extend hw hy pre hit

theorem letter_code (T : SignedGroupChart M A) (L : M.Map l M.one T.letters) :
    M.mem (M.ordered M.one l) T.group.carrier :=
  (T.word_iff _).mpr (code_read.mpr
    ⟨M.laws.infinity.1.2 _ M.laws.infinity.1.1,L,singleton_reduced L⟩)

theorem WordEvaluator.hom (P : WordEvaluator T G h E)
    (cancel : ∀ b, M.mem b T.letters →
      G.prod (M.app h b) (M.app h (M.app T.opposite b)) = G.id) :
    Hom T.group G E := by
  refine ⟨P.graph,P.empty,?_⟩
  intro x y hx hy
  have px := (P.graph.2 _ hx).1
  obtain ⟨X,Xr⟩ := M.cut T.group.carrier
    (push T.group.mul (push x (push E (push G.mul (M.env (M.app E x))))))
    (fun s => ∃ v z k, MulValues M (s 1) (s 2) (s 0) z ∧ M.atPair (s 3) z k ∧
      M.atPair (s 3) (s 0) v ∧ MulValues M (s 4) (s 5) v k)
    (by unfold MulValues; sets16410)
  have read (z) (hz : M.mem z T.group.carrier) : M.mem z X ↔
      M.app E (T.group.prod x z) = G.prod (M.app E x) (M.app E z) := by
    rw [Xr]
    constructor
    · rintro ⟨_,v,w,k,eq,wk,zv,p⟩
      have a := (mul_values_iff T.group hx hz).mp eq
      have b := map_at P.graph zv
      subst w v
      exact (map_at P.graph wk).trans ((mul_values_iff G px (P.graph.2 _ hz).1).mp p).symm
    · intro eq
      exact ⟨hz,_,_,_,(mul_values_iff T.group hx hz).mpr rfl,
        (P.graph.2 _ (product_mem T.group hx hz)).2,(P.graph.2 _ hz).2,
        (mul_values_iff G px (P.graph.2 _ hz).1).mpr eq.symm⟩
  apply (read y hy).mp
  refine signed_closure T ((read _ T.group.unit_mem).mpr ?_) ?_ _ hy
  · unfold GroupCode.prod
    rw [(T.group.unit_law _ hx).2,P.empty,(G.unit_law _ px).2]
  intro z b l hz ih hb L tip
  have hv := letter_code T L
  have xz := product_mem T.group hx hz
  have s (u) (hu : M.mem u T.group.carrier) :=
    P.step cancel hu (product_mem T.group hu hv) (product_single_step T.word_iff T.product hu L tip)
  apply (read _ (product_mem T.group hz hv)).mpr
  have assoc : T.group.prod x (T.group.prod z (M.ordered M.one l)) =
      T.group.prod (T.group.prod x z) (M.ordered M.one l) := (T.group.assoc _ _ _ hx hz hv).symm
  rw [assoc,s _ xz,s _ hz,(read _ hz).mp ih]
  exact G.assoc _ _ _ px (P.graph.2 _ hz).1 (P.letters.2 _ hb).1

theorem signed_generator_hom (T : SignedGroupChart M A) (H : M.Map α A G.carrier) :
    ∃ E, Hom T.group G E ∧ ∀ i l, M.mem i A → M.Map l M.one T.letters →
      M.atPair l M.empty (M.ordered i M.empty) → M.app E (M.ordered M.one l) = M.app α i := by
  obtain ⟨h,F,pos,inv⟩ := signed_assignment (G := G) T H
  obtain ⟨E,P⟩ := word_evaluator (G := G) T F
  refine ⟨E,P.hom inv,?_⟩
  intro i l hi L tip
  have st : Step M T.opposite T.group.id (M.ordered i M.empty) (M.ordered M.one l) := by
    rw [T.identity]
    exact empty_step_singleton tip
  have k := P.step inv T.group.unit_mem (letter_code T L) st
  rw [P.empty,pos _ hi] at k
  exact k.trans (G.unit_law _ (H.2 _ hi).1).1
end IU16410.DouchaMixed
