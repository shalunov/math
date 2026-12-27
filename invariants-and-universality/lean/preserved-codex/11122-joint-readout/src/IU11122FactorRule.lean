import IU11122FunctionValues

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

def AlgebraRule (V : ZFCModel.{0}) (ω two s y c : V.obj) :=
  (∀ u, V.mem u y ↔ V.Map u s two) ∧
  Closed V y ω c ∧ (∀ e, Raw V s y ω two e → V.mem e c) ∧
  ∀ b, Closed V y ω b → (∀ e, Raw V s y ω two e → V.mem e b) → V.sub c b

theorem dAlgebraRule (V : ZFCModel.{0}) (ω two s y c : Nat) :
    V.D (fun e => AlgebraRule V (e ω) (e two) (e s) (e y) (e c)) := by
  unfold AlgebraRule
  repeat' first | apply dRaw | apply dClosed | apply D.graph | apply D.atom | apply D.sub |
    apply D.every | apply D.imp | apply D.iff | apply D.both

theorem algebra_rule : AlgebraRule V V.omega V.two s y c ↔ Algebra V s y c := by
  unfold AlgebraRule ProductSpace.Algebra Generated Space
  refine and_congr_right fun sp => ?_
  have eq : ∀ b, (∀ e, Raw V s y V.omega V.two e → V.mem e b) ↔
      (∀ e, ProductSpace.Basic V s y e → V.mem e b) := fun _ =>
    forall_congr' fun _ => imp_congr (raw_iff sp) Iff.rfl
  exact and_congr (closed_iff (V := V)) (and_congr (eq _) (forall_congr' fun _ =>
    imp_congr (closed_iff (V := V)) (imp_congr (eq _) Iff.rfl)))

def FactorRule (V : ZFCModel.{0}) (ω two j x b e s y c r h : V.obj) :=
  V.sub s j ∧ V.AtMost s ω ∧ AlgebraRule V ω two s y c ∧
  V.Map r x y ∧ (∀ a, V.mem a c → ∃ t, V.mem t b ∧ Pull V x r a t) ∧
  (∀ a, V.mem a x → ∀ i, V.mem i s → ∃ u w, V.atPair r a u ∧ V.atPair u i w ∧ V.atPair a i w) ∧
  V.Map h ω c ∧ ∀ n, V.mem n ω → ∃ a t, V.atPair h n a ∧ V.atPair e n t ∧ Pull V x r a t

theorem dFactorRule (V : ZFCModel.{0}) (ω two j x b e s y c r h : Nat) :
    V.D (fun z => FactorRule V (z ω) (z two) (z j) (z x) (z b) (z e)
      (z s) (z y) (z c) (z r) (z h)) := by
  unfold FactorRule
  repeat' first | apply dAlgebraRule | apply dPull | apply D.atom | apply D.sub |
    apply D.atMost | apply D.graph | apply D.atPair | apply D.both | apply D.some |
    apply D.every | apply D.imp

theorem factor_rule (alg : Algebra V j x b) (me : V.Map e V.omega b) :
    FactorRule V V.omega V.two j x b e s y c r h ↔
      V.sub s j ∧ V.AtMost s V.omega ∧ Algebra V s y c ∧ Meas V.toSets x b y c r ∧
      Restricts V x s r ∧ V.Map h V.omega c ∧ ∀ n, V.mem n V.omega →
        Pre V.toSets x r (V.app h n) (V.app e n) := by
  constructor
  · rintro ⟨sj,sm,ar,mr,pull,res,mh,pre⟩
    have ay := algebra_rule.mp ar
    refine ⟨sj,sm,ay,⟨mr,fun a ma => ?_⟩,?_,mh,?_⟩
    · obtain ⟨t,mt,k⟩ := pull _ ma
      exact ⟨t,mt,(pull_iff mr).mp k⟩
    · intro a ma i mi
      obtain ⟨u,w,m,l,k⟩ := res a ma i mi
      rw [map_at mr m]
      have uy : V.mem u y := (pair_domain mr m).2
      exact (map_at ((ay.1 _).mp uy) l).trans (map_at ((alg.1 _).mp ma) k).symm
    intro n mn
    obtain ⟨a,t,l,k,z⟩ := pre n mn
    rw [map_at mh l,map_at me k]
    exact (pull_iff mr).mp z
  rintro ⟨sj,sm,ay,⟨mr,pull⟩,res,mh,pre⟩
  refine ⟨sj,sm,algebra_rule.mpr ay,mr,fun a ma => ?_,?_,mh,fun n mn =>
    ⟨_,_,(mh.2 n mn).2,(me.2 n mn).2,(pull_iff mr).mpr (pre n mn)⟩⟩
  · obtain ⟨t,mt,k⟩ := pull _ ma
    exact ⟨t,mt,(pull_iff mr).mpr k⟩
  intro a ma i mi
  have w := (mr.2 a ma)
  exact ⟨_,_,w.2,(((ay.1 _).mp w.1).2 i mi).2,
    (res _ ma _ mi).symm ▸ (((alg.1 _).mp ma).2 i (sj _ mi)).2⟩

def BankRule (V : ZFCModel.{0}) (ω nul C E b μ p σ q e : V.obj) :=
  V.Map e ω b ∧ ∀ n, V.mem n ω →
    ∃ a t, V.atPair q n a ∧ V.atPair e n t ∧ Value V C E b μ nul p σ a t

theorem dBankRule (V : ZFCModel.{0}) (ω nul C E b μ p σ q e : Nat) :
    V.D (fun z => BankRule V (z ω) (z nul) (z C) (z E) (z b) (z μ)
      (z p) (z σ) (z q) (z e)) := by
  unfold BankRule
  repeat' first | apply dValue | apply D.graph | apply D.atom | apply D.atPair |
    apply D.both | apply D.some | apply D.every | apply D.imp

theorem bank_rule (mq : V.Map q V.omega Q) :
    BankRule V V.omega V.empty C E b μ p σ q e ↔
    V.Map e V.omega b ∧ ∀ n, V.mem n V.omega →
      Value V C E b μ V.empty p σ (V.app q n) (V.app e n) := by
  refine and_congr_right fun me => forall_congr' fun n => imp_congr_right fun mn => ?_
  constructor
  · rintro ⟨a,t,l,k,val⟩
    rw [map_at mq l,map_at me k]
    exact val
  exact fun val => ⟨_,_,(mq.2 n mn).2,(me.2 n mn).2,val⟩

end
end IU11122
