import IU11121LexBoundary
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

theorem cut_total (ca : Cut V.toSets a) (cd : Cut V.toSets d) : V.sub a d ∨ V.sub d a := by
  by_cases h : V.sub a d
  · exact .inl h
  right
  intro z zd
  unfold Sets.sub at h
  obtain ⟨t,ta,td⟩ := not_forall.mp h |>.imp fun _ => not_imp.mp
  obtain ⟨pt,s,sa,lt⟩ := ca.2.1 _ ta
  obtain ⟨i,j,_,jp,rfl⟩ := read_pos pt
  obtain ⟨u,v,_,vp,rfl⟩ := read_pos (ca.2.1 _ sa).1
  obtain ⟨l,m,_,mp,rfl⟩ := read_pos (cd.2.1 _ zd).1
  have le : l*j ≤ i*m := le_of_not_gt fun bad =>
    td (cd.2.2 _ _ pt zd ((frac_lt jp mp).mpr bad))
  apply ca.2.2 _ _ (cd.2.1 _ zd).1 sa
  apply (frac_lt mp vp).mpr
  exact (times_iff jp).mp (calc
    _ = l*j*v := by ring
    _ ≤ i*m*v := mul_le_mul_of_nonneg_right le vp.le
    _ = i*v*m := by ring
    _ < u*j*m := times_lt ((frac_lt jp vp).mp lt) mp
    _ = _ := by ring)

theorem prefix_agree (ma : V.Map a V.omega V.two) (md : V.Map d V.omega V.two)
    (e : SameBelow V d r n) (hn : V.mem n V.omega)
    (no : ¬ LexBit V d a) (late : ¬ LexBit V a r) : SameBelow V d a n := by
  rcases lex_cases ma md with rfl|⟨t,ht,bef⟩|bad
  · exact fun _ _ _ => Iff.rfl
  · have miss : ¬ V.mem t n := fun h =>
      late ⟨t,ht,close_right bef (fun i hi => e i (((V.mem_succ _ _).mp hi).elim
        (fun m => (ord_mem V.omega_ord hn).1 _ h _ m) (fun eq => eq.symm ▸ h)))⟩
    intro i hi y
    have it : V.mem i t := by
      rcases V.omega_ord.2.2 n t hn ht with rfl|l|l
      · exact hi
      · exact (ord_mem V.omega_ord ht).1 _ l _ hi
      exact (miss l).elim
    exact (bef.2.2 i it y).symm
  exact (no bad).elim

theorem prefix_agree' (ma : V.Map a V.omega V.two) (md : V.Map d V.omega V.two)
    (e : SameBelow V d r n) (hn : V.mem n V.omega)
    (no : ¬ LexBit V a d) (early : LexBit V a r) : SameBelow V d a n := by
  rcases lex_cases ma md with rfl|bad|⟨t,ht,bef⟩
  · exact fun _ _ _ => Iff.rfl
  · exact (no bad).elim
  obtain ⟨u,hu,first⟩ := early
  have miss : ¬ V.mem u n := fun h =>
    no ⟨u,hu,close_right first (fun i hi y => (e i (((V.mem_succ _ _).mp hi).elim
      (fun m => (ord_mem V.omega_ord hn).1 _ h _ m) (fun eq => eq.symm ▸ h)) y).symm)⟩
  intro i hi y
  have iu : V.mem i u := by
    rcases V.omega_ord.2.2 n u hn hu with rfl|l|l
    · exact hi
    · exact (ord_mem V.omega_ord hu).1 _ l _ hi
    exact (miss l).elim
  exact (e i hi y).trans (first.2.2 i iu y).symm

variable (P : Data V V.omega x b c f g) (rank : Ranks V x b g l)
include P rank

theorem rank_cut (hr : V.mem r x) : Cut V.toSets (V.app l r) := by
  obtain ⟨_,h,_,e⟩ := rank.2 _ hr
  rw [e]; exact P.cut h

theorem rank_mono (ha : V.mem a x) (hd : V.mem d x) (lt : LexBit V a d) :
    V.sub (V.app l a) (V.app l d) := by
  obtain ⟨p,hp,pa,ea⟩ := rank.2 _ ha
  obtain ⟨q,hq,qd,ed⟩ := rank.2 _ hd
  rw [ea,ed]
  apply P.mono hp hq
  intro z hz
  obtain ⟨zx,bef⟩ := (pa z).mp hz
  exact (qd _).mpr ⟨zx,lex_trans ((P.alg.1 _).mp ha) bef lt⟩

theorem rank_upper (ha : V.mem a b) (ct : Cut V.toSets t)
    (bound : ∀ r, V.mem r a → V.sub (V.app l r) t) : V.sub (V.app g a) t := by
  by_cases ne : a = V.empty
  · rw [ne,P.empty]; exact (finite_zero V t).1
  obtain ⟨z,zx,ap,top⟩ := lex_boundary P.alg.1 (P.sub ha) (inhabited_of_ne (V := V) ne) V.empty
  apply reflect_sub (P.cut ha) ct (allowance V)
  intro m hm
  obtain ⟨w,hw,zero,cell⟩ := P.prefix_cell zx hm
  obtain ⟨r,ra,eq⟩ := ap m.val m.num
  obtain ⟨p,hp,pr,ep⟩ := rank.2 _ (P.sub ha _ ra)
  have le := P.cover_cost hp hw ha (by
    intro s sa
    have sx := P.sub ha s sa
    by_cases h : LexBit V s r
    · exact .inl ((pr _).mpr ⟨sx,h⟩)
    exact .inr ((cell _).mpr ⟨sx,prefix_agree ((P.alg.1 _).mp sx)
      ((P.alg.1 _).mp zx) eq m.num ((top _ sa).1 rfl) h⟩)) hm
  rw [zero,add_zero] at le
  exact le.trans (add_le_add_left (idx_mono (P.cut hp) ct hm (ep ▸ bound _ ra)) _)

theorem rank_lower (ha : V.mem a b) (ct : Cut V.toSets t) (tx : V.sub t (V.app g x))
    (bound : ∀ r, V.mem r x → ¬ V.mem r a → V.sub t (V.app l r)) : V.sub t (V.app g a) := by
  obtain ⟨d,df⟩ := difference V.laws x a
  by_cases ne : d = V.empty
  · have eq : a = x := sub_eq (V := V) (P.sub ha) (fun z hz =>
      Classical.byContradiction fun bad => V.laws.empty_spec _ (ne ▸ (df _).mpr ⟨hz,bad⟩))
    rwa [eq]
  have dx : V.sub d x := fun _ h => ((df _).mp h).1
  obtain ⟨z,zx,ap,low⟩ := lex_boundary P.alg.1 dx (inhabited_of_ne (V := V) ne) V.one
  apply reflect_sub ct (P.cut ha) (allowance V)
  intro m hm
  obtain ⟨w,hw,zero,cell⟩ := P.prefix_cell zx hm
  obtain ⟨r,rd,eq⟩ := ap m.val m.num
  obtain ⟨p,hp,pr,ep⟩ := rank.2 _ (dx _ rd)
  have le := P.cover_cost ha hw hp (by
    intro s sp
    obtain ⟨sx,h⟩ := (pr _).mp sp
    apply or_iff_not_imp_left.mpr
    intro no
    exact (cell _).mpr ⟨sx,prefix_agree' ((P.alg.1 _).mp sx)
      ((P.alg.1 _).mp zx) eq m.num ((low _ ((df _).mpr ⟨sx,no⟩)).2 (Forcing.one_ne V.laws)) h⟩) hm
  rw [zero,add_zero] at le
  exact (idx_mono ct (P.cut hp) hm (ep ▸ bound r (dx _ rd) ((df _).mp rd).2)).trans le

end
end IU11121.ProductSpace
