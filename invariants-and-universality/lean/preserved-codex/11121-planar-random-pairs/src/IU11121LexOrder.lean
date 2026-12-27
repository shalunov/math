import IU11121PairArray
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

def FirstBit (V : ZFCModel.{0}) (a d n : V.obj) :=
  V.atPair a n V.empty ∧ V.atPair d n V.one ∧
  ∀ m, V.mem m n → ∀ y, V.atPair a m y ↔ V.atPair d m y

def LexBit (V : ZFCModel.{0}) (a d : V.obj) :=
  ∃ n, V.mem n V.omega ∧ FirstBit V a d n

theorem dLexBit (V : ZFCModel.{0}) (a d : Nat) :
    V.D (fun s => LexBit V (s a) (s d)) := by
  unfold LexBit FirstBit
  treeCode V


def SameBelow (V : ZFCModel.{0}) (a d n : V.obj) :=
  ∀ m, V.mem m n → ∀ y, V.atPair a m y ↔ V.atPair d m y

theorem eq_below (ma : V.Map a V.omega V.two) (md : V.Map d V.omega V.two)
    (hn : V.mem n V.omega) :
    SameBelow V a d n ↔ ∀ z, V.mem z n → V.app a z = V.app d z := by
  constructor
  · exact fun e z hz => map_at ma ((e z hz _).mpr (md.2 _ (V.omega_ord.1 n hn z hz)).2)
  intro e z hz y
  have hw := V.omega_ord.1 n hn z hz
  exact ⟨fun p => ((e z hz).symm.trans (map_at ma p)) ▸ (md.2 _ hw).2,
    fun p => ((e z hz).trans (map_at md p)) ▸ (ma.2 _ hw).2⟩

theorem lex_left (ma : V.Map a V.omega V.two) (h : LexBit V a d) : a ≠ d := by
  rintro rfl
  obtain ⟨n,_,e,f,_⟩ := h
  exact Forcing.one_ne V.laws ((map_at ma f).symm.trans (map_at ma e))

theorem lex_trans (md : V.Map d V.omega V.two) (l : LexBit V a d) (r : LexBit V d e) :
    LexBit V a e := by
  obtain ⟨n,hn,na,nd,v⟩ := l
  obtain ⟨m,hm,md',me,w⟩ := r
  rcases V.omega_ord.2.2 n m hn hm with rfl|lt|lt
  · exact (Forcing.one_ne V.laws ((map_at md nd).symm.trans (map_at md md'))).elim
  · exact ⟨n,hn,na,(w _ lt _).mp nd,fun i hi z =>
      (v i hi z).trans (w i ((ord_mem V.omega_ord hm).1 _ lt _ hi) z)⟩
  exact ⟨m,hm,(v _ lt _).mpr md',me,fun i hi z =>
    (v i ((ord_mem V.omega_ord hn).1 _ lt _ hi) z).trans (w i hi z)⟩

theorem lex_cases (ma : V.Map a V.omega V.two) (md : V.Map d V.omega V.two) :
    a = d ∨ LexBit V a d ∨ LexBit V d a := by
  apply or_iff_not_imp_left.mpr
  intro ne
  obtain ⟨s,hs⟩ := V.cut V.omega (push a (V.env d))
    (fun w => ¬ ∀ y, V.atPair (w 1) (w 0) y ↔ V.atPair (w 2) (w 0) y) (by sets16410)
  have mem (i) : V.mem i s ↔ V.mem i V.omega ∧ ¬ ∀ y, V.atPair a i y ↔ V.atPair d i y := hs i
  have sn : s ≠ V.empty := by
    intro eq
    apply ne
    apply V.map_ext ma md
    intro i hi
    have same := Classical.byContradiction (p := ∀ y, V.atPair a i y ↔ V.atPair d i y)
      (fun no => V.laws.empty_spec i (eq ▸ (mem _).mpr ⟨hi,no⟩))
    exact map_at ma ((same _).mpr (md.2 _ hi).2)
  obtain ⟨n,mn,lo⟩ := V.laws.foundation s sn
  obtain ⟨hn,no⟩ := (mem _).mp mn
  have same : SameBelow V a d n := fun i hi =>
    Classical.byContradiction fun bad => lo _ hi ((mem _).mpr ⟨V.omega_ord.1 _ hn _ hi,bad⟩)
  have neq : V.app a n ≠ V.app d n := fun eq => no (fun y =>
    ⟨fun p => (eq.symm.trans (map_at ma p)) ▸ (md.2 _ hn).2,
      fun p => (eq.trans (map_at md p)) ▸ (ma.2 _ hn).2⟩)
  rcases (Forcing.two_iff V.laws _).mp (ma.2 _ hn).1 with ea|ea <;>
    rcases (Forcing.two_iff V.laws _).mp (md.2 _ hn).1 with ed|ed
  · exact (neq (ea.trans ed.symm)).elim
  · exact .inl ⟨n,hn,ea ▸ (ma.2 _ hn).2,ed ▸ (md.2 _ hn).2,same⟩
  · exact .inr ⟨n,hn,ed ▸ (md.2 _ hn).2,ea ▸ (ma.2 _ hn).2,fun i h y => (same i h y).symm⟩
  exact (neq (ea.trans ed.symm)).elim

theorem close_left (first : FirstBit V a d n) (eq : SameBelow V a e (V.succ n)) :
    FirstBit V e d n :=
  ⟨(eq n ((V.mem_succ _ _).mpr (.inr rfl)) _).mp first.1,first.2.1,fun i hi y =>
    (eq _ ((V.mem_succ _ _).mpr (.inl hi)) y).symm.trans (first.2.2 i hi y)⟩

theorem close_right (first : FirstBit V a d n) (eq : SameBelow V d e (V.succ n)) :
    FirstBit V a e n :=
  ⟨first.1,(eq n ((V.mem_succ _ _).mpr (.inr rfl)) _).mp first.2.1,fun i hi y =>
    (first.2.2 i hi y).trans (eq _ ((V.mem_succ _ _).mpr (.inl hi)) y)⟩

end
end IU11121.ProductSpace
