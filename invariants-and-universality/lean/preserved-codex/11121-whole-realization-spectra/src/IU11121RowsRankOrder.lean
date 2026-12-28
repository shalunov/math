import IU11121RowsFullSize
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem rank_gap (P : Data V V.omega x b c f g) (rank : Ranks V x b g l)
    (ma : V.mem a x) (mv : V.mem v x) (mt : V.mem t x)
    (lo : LexBit V a v) (hi : LexBit V v t) : V.app l a ≠ V.app l t := by
  intro eq
  obtain ⟨n,mn,fn⟩ := lo
  obtain ⟨j,mj,fj⟩ := hi
  have both : ∃ k, V.mem k V.omega ∧ V.sub (V.succ n) k ∧ V.sub (V.succ j) k := by
    have sn := V.laws.infinity.1.2 _ mn
    have sj := V.laws.infinity.1.2 _ mj
    rcases V.omega_ord.2.2 _ _ sn sj with e|e|e
    · exact ⟨_,sn,fun _ h => h,fun i h => e.symm ▸ h⟩
    · exact ⟨_,sj,(ord_mem V.omega_ord sj).1 _ e,fun _ h => h⟩
    exact ⟨_,sn,fun _ h => h,(ord_mem V.omega_ord sn).1 _ e⟩
  obtain ⟨k,mk,left,right⟩ := both
  have bin := (P.alg.1 _).mp mv
  have init := omega_init mk
  obtain ⟨u,mu,ev⟩ := restrict_map bin init.1
  obtain ⟨d,md,cy,_⟩ := cylinder P.alg init mu
  obtain ⟨_,sp⟩ := V.map_space k V.two
  obtain ⟨mc,_,pos⟩ := cylinder_value P.alg.1 P.led init mu cy sp
  apply pos
  rw [← P.same mc]
  apply rank_atomless P rank (rank_cut P rank ma) (rank_le_full P rank ma) md
  intro r mr
  obtain ⟨rx,rd⟩ := (cy r).mp mr
  have same := (eq_below bin ((P.alg.1 r).mp rx) mk).mpr fun i mi =>
    (ev _ mi).symm.trans (rd _ mi).symm
  have low : LexBit V a r := ⟨_,mn,close_right fn fun i m => same _ (left i m)⟩
  have high : LexBit V r t := ⟨_,mj,close_left fj fun i m => same _ (right i m)⟩
  exact sub_eq (V := V) (eq.symm ▸ rank_mono P rank rx mt high) (rank_mono P rank ma rx low)

def LowerTie (V : ZFCModel.{0}) (x l r : V.obj) :=
  ∃ t a, V.mem t x ∧ LexBit V t r ∧ V.atPair l r a ∧ V.atPair l t a

theorem same_rank_flag (P : Data V V.omega x b c f g) (rank : Ranks V x b g l)
    (ma : V.mem a x) (mt : V.mem t x) (eq : V.app l a = V.app l t)
    (flag : LowerTie V x l a ↔ LowerTie V x l t) : a = t := by
  obtain ⟨_,ml⟩ := rank.1
  have sep (a t) (ha : V.mem a x) (ht : V.mem t x) (e : V.app l a = V.app l t)
      (same : LowerTie V x l a ↔ LowerTie V x l t) (lt : LexBit V a t) : False := by
    obtain ⟨r,w,mr,lo,aw,rw⟩ := same.mpr ⟨a,_,ha,lt,(ml.2 _ ht).2,e ▸ (ml.2 _ ha).2⟩
    exact rank_gap P rank mr ha ht lo lt ((map_at ml rw).trans ((map_at ml aw).symm.trans e))
  rcases lex_cases ((P.alg.1 _).mp ma) ((P.alg.1 _).mp mt) with e|h|h
  · exact e
  · exact (sep _ _ ma mt eq flag h).elim
  exact (sep _ _ mt ma eq.symm flag.symm h).elim

end
end IU11121.Spectra.FreshRows
