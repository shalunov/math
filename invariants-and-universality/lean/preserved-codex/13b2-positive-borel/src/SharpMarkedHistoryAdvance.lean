import SharpMarkedHistoryOnExtension
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 48000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {I : V.obj → Prop} {Step : V.obj → V.obj → Prop}

theorem sharp_same_relative_history {a F H : V.obj} (oa : V.Ordinal a)
    (unique : ∀ u x y, Step u x → Step u y → x = y)
    (hF : relativeHistory V Step a F) (hH : relativeHistory V Step a H) : F = H := by
  have agree := relative_history_coherent oa oa unique hF hH
  obtain ⟨_,_,rfl,mF,_⟩ := hF
  obtain ⟨_,_,rfl,mH,_⟩ := hH
  apply V.laws.ext
  intro p
  exact ⟨fun pf => by
    obtain ⟨i,ii,rfl⟩ := mF.1 p pf
    exact (agree i ii ii).symm ▸ (mH.2 i ii).2,
    fun ph => by
      obtain ⟨i,ii,rfl⟩ := mH.1 p ph
      exact (agree i ii ii) ▸ (mF.2 i ii).2⟩

theorem sharp_history_advance (Z : SharpActualInnerZF V I)
    (unique : ∀ u x y, Step u x → Step u y → x = y)
    (closed : ∀ u x, I u → Step u x → I x)
    (s : Nat → V.obj) (sc : ∀ n, I (s n))
    (syntax_ok : ∀ b H, V.Ordinal b → I H →
      (sharpClassSat V.mem I (push H (push b s)) sharpFNewHistory ↔ relativeHistory V Step b H))
    {a F : V.obj} (oa : V.Ordinal a) (hF : relativeHistory V Step a F)
    (old : ∀ b, V.mem b a → ∃ H, I H ∧ relativeHistory V Step b H) : I F := by
  have funn (i H K : V.obj) (ia : V.mem i a) (hc : I H) (kc : I K)
      (h : sharpClassSat V.mem I (push H (push i s)) sharpFNewHistory)
      (k : sharpClassSat V.mem I (push K (push i s)) sharpFNewHistory) : H = K :=
    sharp_same_relative_history (ord_mem oa ia) unique ((syntax_ok i H (ord_mem oa ia) hc).mp h)
      ((syntax_ok i K (ord_mem oa ia) kc).mp k)
  obtain ⟨C,cc,rows⟩ := Z.repl a (Z.ordinals a oa) s sc sharpFNewHistory funn
  have rc (H : V.obj) : V.mem H C ↔ I H ∧ ∃ b, V.mem b a ∧ relativeHistory V Step b H := by
    rw [rows]
    exact and_congr_right fun hc => exists_congr fun b => and_congr_right fun ba =>
      syntax_ok b H (ord_mem oa ba) hc
  obtain ⟨_,_,rfl,mF,rF⟩ := hF
  let U := V.sUnion C
  have uc : I U := Z.union C cc
  have ui (i y : V.obj) : V.atPair U i y ↔ V.mem i a ∧ V.atPair F i y := by
    change V.mem (V.ordered i y) (V.sUnion C) ↔ _
    rw [V.laws.union_spec]
    constructor
    · rintro ⟨H,hc,ih⟩
      obtain ⟨_,b,ba,hH⟩ := (rc H).mp hc
      have agree := relative_history_coherent oa (ord_mem oa ba) unique ⟨_,_,rfl,mF,rF⟩ hH
      obtain ⟨_,_,rfl,mH,_⟩ := hH
      have ib := (pair_domain mH ih).1
      have ia : V.mem i a := ((V.mem_succ b i).mp ib).elim (oa.1 _ ba _) (fun e => e ▸ ba)
      have ia' := (V.mem_succ a i).mpr (.inl ia)
      exact ⟨ia,(agree i ia' ib |>.trans (map_at mH ih)).symm ▸ (mF.2 i ia').2⟩
    · rintro ⟨ia,ih⟩
      obtain ⟨H,hc,hH⟩ := old i ia
      have ic := (V.mem_succ i i).mpr (.inr rfl)
      have agree := relative_history_coherent oa (ord_mem oa ia) unique ⟨_,_,rfl,mF,rF⟩ hH i
        ((V.mem_succ a i).mpr (.inl ia)) ic
      have earlier := hH
      obtain ⟨_,_,rfl,mH,_⟩ := hH
      exact ⟨H,(rc H).mpr ⟨hc,i,ia,earlier⟩,
        (agree.symm.trans (map_at mF ih)).symm ▸ (mH.2 i ic).2⟩
  let x := V.app F a
  have ax : V.atPair F a x := (mF.2 a ((V.mem_succ a a).mpr (.inr rfl))).2
  have rule := rF a x ax
  have xc : I x := by
    by_cases suc : ∃ b, V.mem b a ∧ a = V.succ b
    · obtain ⟨b,ba,e⟩ := suc
      have byF := (mF.2 b ((V.mem_succ a b).mpr (.inl ba))).2
      have yU := (ui _ _).mpr ⟨ba,byF⟩
      exact closed _ _ (sharp_inner_graph_fields Z uc yU).2 (rule.1 _ _ ba e byF)
    · let T := V.sUnion (V.sUnion U)
      have tc : I T := Z.union _ (Z.union _ uc)
      let t := push a (V.env U)
      let f : SharpBoundedFormula := .someMem 1 (sharpBAtPair 3 0 1)
      have fit (y : V.obj) : f.sat V (push y t) ↔ ∃ i, V.mem i a ∧ V.atPair U i y := by
        unfold f
        rw [SharpBoundedFormula.sat_someMem]
        exact exists_congr fun i => and_congr_right fun _ => sharp_bat_pair_sat _ _ _ _
      obtain ⟨R,rc',rr⟩ := sharp_inner_bounded_separation Z tc f t (by
        intro n; cases n with | zero => exact Z.ordinals a oa | succ n => exact uc)
      have range (i y : V.obj) (e : V.atPair U i y) : V.mem y T := by
        have yn : V.mem y (V.pair i y) := (V.laws.pair_spec _ _ _).mpr (.inr rfl)
        have mid : V.mem (V.pair i y) (V.sUnion U) := (V.laws.union_spec _ _).mpr
          ⟨V.ordered i y,e,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩
        exact (V.laws.union_spec _ _).mpr ⟨_,mid,yn⟩
      have er : x = V.sUnion R := by
        apply V.laws.ext
        intro v
        rw [rule.2 suc,(V.laws.union_spec _ _)]
        exact ⟨fun ⟨i,y,ia,iy,vy⟩ => by
          have yU := (ui i y).mpr ⟨ia,iy⟩
          exact ⟨y,(rr y).mpr ⟨range i y yU,(fit y).mpr ⟨i,ia,yU⟩⟩,vy⟩,
          fun ⟨y,yr,vy⟩ => by
            obtain ⟨i,ia,yU⟩ := (fit y).mp ((rr y).mp yr).2
            exact ⟨i,y,ia,((ui i y).mp yU).2,vy⟩⟩
      exact er.symm ▸ Z.union _ rc'
  let axP := V.ordered a x
  have axc : I axP := Z.pair _ _ (Z.pair _ _ (Z.ordinals a oa) (Z.ordinals a oa))
    (Z.pair _ _ (Z.ordinals a oa) xc)
  let F' := V.sUnion (V.pair U (V.singleton axP))
  have ff' : F = F' := by
    apply V.laws.ext
    intro p
    change V.mem p F ↔ V.mem p (V.sUnion (V.pair U (V.singleton axP)))
    rw [V.laws.union_spec]
    constructor
    · intro pf
      obtain ⟨i,ii,rfl⟩ := mF.1 p pf
      rcases (V.mem_succ a i).mp ii with ia|rfl
      · exact ⟨U,(V.laws.pair_spec _ _ _).mpr (.inl rfl),(ui _ _).mpr ⟨ia,pf⟩⟩
      · exact ⟨V.singleton axP,(V.laws.pair_spec _ _ _).mpr (.inr rfl),
          (V.laws.pair_spec _ _ _).mpr (.inl rfl)⟩
    · rintro ⟨q,qp,pq⟩
      rcases (V.laws.pair_spec _ _ _).mp qp with rfl|rfl
      · obtain ⟨H,hc,pH⟩ := (V.laws.union_spec _ _).mp pq
        obtain ⟨_,b,ba,_,_,rfl,mH,rH⟩ := (rc H).mp hc
        obtain ⟨i,ii,rfl⟩ := mH.1 _ pH
        exact ((ui _ _).mp pq).2
      · exact (((V.laws.pair_spec _ _ _).mp pq).elim id id).symm ▸ ax
  exact ff'.symm ▸ Z.union _ (Z.pair _ _ uc (Z.pair _ _ axc axc))

end IU13B2.Dyadic.InternalTree.Loom
