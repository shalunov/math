import SharpRootedScope
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

theorem sharp_tag_natural (V : ZFCModel.{0}) (i : Nat) : V.mem (sharpTag V i) V.omega := by
  induction i with
  | zero => exact V.laws.infinity.1.1
  | succ i h => exact V.laws.infinity.1.2 _ h

private theorem upper {V : ZFCModel.{0}} {x y : V.obj} (hx : V.mem x V.omega)
    (hy : V.mem y V.omega) : ∃ b, V.mem b V.omega ∧ V.mem x b ∧ V.sub y b := by
  rcases V.omega_ord.2.2 x y hx hy with eq|lt|gt
  · subst y
    exact ⟨V.succ x,V.laws.infinity.1.2 _ hx,(V.mem_succ _ _).mpr (.inr rfl),
      fun z hz => (V.mem_succ _ _).mpr (.inl hz)⟩
  · exact ⟨y,hy,lt,fun z hz => hz⟩
  · exact ⟨V.succ x,V.laws.infinity.1.2 _ hx,(V.mem_succ _ _).mpr (.inr rfl),
      fun z hz => (V.mem_succ _ _).mpr (.inl (V.omega_ord.2.1 _ hx _ gt _ hz))⟩

/-- The actual parser record's rooted finite scope. Every tag/value
used below the root remains inside an internal finite code bound. -/
theorem sharp_decoded_root_scope {V : ZFCModel.{0}} {P e k : V.obj}
    (pairs : V.Product V.omega V.omega P)
    (data : V.Map e V.omega (V.power P)) (rank : V.Map k V.omega V.omega)
    (grammar : sharpCodeGrammar V V.omega (sharpLiteralMasks V) e)
    (decrease : sharpParserRanks V (sharpChildrenTags V) e k) :
    ∃ L R H At,
      V.Rel V.omega V.omega L (sharpTagAt V e (sharpTag V 5)) ∧
      V.Rel V.omega V.omega R (sharpTagAt V e (sharpTag V 6)) ∧
      V.Rel V.omega V.omega H (sharpTagAt V e (sharpTag V 7)) ∧
      V.Rel V.omega V.omega At (fun i j =>
        ∃ t : V.obj, (t = sharpTag V 0 ∨ t = sharpTag V 1 ∨ t = sharpTag V 2 ∨
          t = sharpTag V 3 ∨ t = sharpTag V 4) ∧ sharpTagAt V e t i j) ∧
      ∀ i, V.mem i V.omega → ∃ C b, V.mem i C ∧
        sharpCodeScope V L R H At C b V.omega := by
  have edges (t : V.obj) : ∃ F, V.Rel V.omega V.omega F (sharpTagAt V e t) := by
    obtain ⟨F,hF⟩ := V.relate V.omega V.omega (push e (V.env t))
      (fun s => sharpTagAt V (s 2) (s 3) (s 0) (s 1)) (by unfold sharpTagAt; int16410)
    exact ⟨F,hF⟩
  obtain ⟨L,l⟩ := edges (sharpTag V 5)
  obtain ⟨R,r⟩ := edges (sharpTag V 6)
  obtain ⟨H,h⟩ := edges (sharpTag V 7)
  obtain ⟨At,a⟩ := V.relate V.omega V.omega
    (push e (push (sharpTag V 0) (push (sharpTag V 1) (push (sharpTag V 2)
      (push (sharpTag V 3) (V.env (sharpTag V 4)))))))
    (fun s => ∃ t, (t = s 3 ∨ t = s 4 ∨ t = s 5 ∨ t = s 6 ∨ t = s 7) ∧
      sharpTagAt V (s 2) t (s 0) (s 1)) (by unfold sharpTagAt; int16410)
  change V.Rel V.omega V.omega At (fun i j => ∃ t, (t = sharpTag V 0 ∨
    t = sharpTag V 1 ∨ t = sharpTag V 2 ∨ t = sharpTag V 3 ∨ t = sharpTag V 4) ∧
    sharpTagAt V e t i j) at a
  refine ⟨L,R,H,At,l,r,h,a,?_⟩
  have func (F : V.obj) (tag : Nat) (rel : V.Rel V.omega V.omega F (sharpTagAt V e (sharpTag V tag)))
      (i j m : V.obj) (x : V.atPair F i j) (y : V.atPair F i m) : j = m := by
    obtain ⟨hi,hj⟩ := sharp_rel_bound rel i j x
    have hm := (sharp_rel_bound rel i m y).2
    exact grammar.1 _ _ _ _ (sharp_tag_natural V tag)
      ((rel.2 i j hi hj).mp x) ((rel.2 i m hi hm).mp y)
  have small (F : V.obj) (tag : Nat) (rt : V.Rel V.omega V.omega F (sharpTagAt V e (sharpTag V tag)))
      (ct : V.mem (sharpTag V tag) (sharpChildrenTags V)) (i j : V.obj) (x : V.atPair F i j) :
      V.mem j V.omega ∧ V.mem (V.app k j) (V.app k i) := by
    obtain ⟨hi,hj⟩ := sharp_rel_bound rt i j x
    exact ⟨hj,decrease _ _ _ _ _ ct ((rt.2 i j hi hj).mp x) (rank.2 i hi).2 (rank.2 j hj).2⟩
  have natural_result (tag : Nat) (i j : V.obj) (h : sharpTagAt V e (sharpTag V tag) i j) :
      V.mem j V.omega := by
    obtain ⟨d,ed,xy⟩ := h
    have dp := (V.laws.power_spec _ _).mp (pair_domain data ed).2
    obtain ⟨i',j',_,hj',eq⟩ := (pairs _).mp (dp _ xy)
    obtain ⟨_,rfl⟩ := ordered_inj (M := V) eq
    exact hj'
  apply sharp_rooted_scope rank
  · intro T ht
    rcases ht with rfl|rfl|rfl
    · exact func T 5 l
    · exact func T 6 r
    · exact func T 7 h
  · intro i j _ b
    rcases b with b|b|b
    · exact small L 5 l (sharp_child_tags V).1 i j b
    · exact small R 6 r (sharp_child_tags V).2.1 i j b
    · exact small H 7 h (sharp_child_tags V).2.2 i j b
  · intro i hi
    have local_bound (tags : List Nat) : ∃ b, V.mem b V.omega ∧ V.mem i b ∧
        ∀ t ∈ tags, ∀ j, sharpTagAt V e (sharpTag V t) i j → V.mem j b := by
      induction tags with
      | nil =>
        exact ⟨V.succ i,V.laws.infinity.1.2 _ hi,(V.mem_succ _ _).mpr (.inr rfl),
          fun t h => (List.not_mem_nil h).elim⟩
      | cons t ts ih =>
        obtain ⟨b,hb,ib,bb⟩ := ih
        by_cases h : ∃ j, sharpTagAt V e (sharpTag V t) i j
        · obtain ⟨j,ej⟩ := h
          obtain ⟨w,hw,jw,bw⟩ := upper (natural_result t i j ej) hb
          refine ⟨w,hw,bw i ib,?_⟩
          intro t' ht' j' u
          rcases List.mem_cons.mp ht' with eq|ht'
          · subst t'
            exact (grammar.1 _ _ _ _ (sharp_tag_natural V t) ej u) ▸ jw
          · exact bw j' (bb t' ht' j' u)
        · refine ⟨b,hb,ib,?_⟩
          intro t' ht' j u
          rcases List.mem_cons.mp ht' with rfl|ht'
          · exact (h ⟨j,u⟩).elim
          · exact bb t' ht' j u
    obtain ⟨b,hb,ib,read⟩ := local_bound [0,1,2,3,4]
    refine ⟨b,hb,ib,?_⟩
    intro j e
    obtain ⟨_,hj⟩ := sharp_rel_bound a i j e
    obtain ⟨_,t,u⟩ := (a.2 i j hi hj).mp e
    rcases t with rfl|rfl|rfl|rfl|rfl
    · exact read 0 (by decide) j u
    · exact read 1 (by decide) j u
    · exact read 2 (by decide) j u
    · exact read 3 (by decide) j u
    · exact read 4 (by decide) j u

end IU13B2.Dyadic.InternalTree.Loom
