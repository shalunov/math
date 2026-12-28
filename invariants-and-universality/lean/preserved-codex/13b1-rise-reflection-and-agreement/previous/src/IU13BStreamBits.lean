import IU13BSuccessorHits
import DyaCylinder

namespace IU13B.ModelBT.Wadge.Rank.Successor
open IU16410 IU16410.ZFCModel IU11121.Forcing Line.Lz Line.Dyad
open IU13B2.Dyadic IU13B1.Large
variable {M E : ZFCModel.{0}} {P V T X p q x y i j A B α β : M.obj} {G : Set M.obj}
set_option maxHeartbeats 1600000

variable {r s k l n u v w a b c h H K Z : M.obj}

def Stream (M : ZFCModel.{0}) (r : M.obj) :=
  ∀ i, M.mem i M.omega → ∃ k, M.mem k M.omega ∧ Term M M.omega (C M) r i k

def Sample (M : ZFCModel.{0}) (j i n : M.obj) :=
  (M.mem i j ∧ n = j) ∨ (¬M.mem i j ∧ n = M.succ i)

def Bit (M : ZFCModel.{0}) (o c r j x i : M.obj) :=
  ∃ n v, Sample M j i n ∧ Out M o c r n x v ∧ M.mem i v

theorem dBit (M : ZFCModel.{0}) (o c r j x i : ℕ) :
    M.D (fun s => Bit M (s o) (s c) (s r) (s j) (s x) (s i)) := by
  unfold Bit Sample
  repeat first | apply dOut | apply ZFCModel.D.some | apply ZFCModel.D.both | apply ZFCModel.D.neg |
    apply ZFCModel.D.atom | apply ZFCModel.D.equal | apply ZFCModel.D.succEq | apply ZFCModel.D.either

theorem sample (a : M.mem j M.omega) (b : M.mem i M.omega) :
    ∃ n, Sample M j i n ∧ M.mem n M.omega ∧ M.mem i n ∧ ¬M.mem n j := by
  by_cases e : M.mem i j
  · exact ⟨j,.inl ⟨e,rfl⟩,a,e,not_self M _⟩
  have t := (M.mem_succ i i).mpr (.inr rfl)
  exact ⟨_,.inr ⟨e,rfl⟩,M.laws.infinity.1.2 _ b,t,
    fun g => e (M.omega_ord.2.1 _ a _ g _ t)⟩

theorem sample_unique (a : Sample M j i n) (b : Sample M j i k) : n = k := by
  rcases a with ⟨t,rfl⟩|⟨t,rfl⟩ <;> rcases b with ⟨g,rfl⟩|⟨g,rfl⟩
  · rfl
  · exact (g t).elim
  · exact (t g).elim
  rfl

theorem evaluate (s : Stream M r) (t : Sample M j i n) (hn : M.mem n M.omega)
    (e : Out M M.omega (C M) r n x v) :
    Bit M M.omega (C M) r j x i ↔ M.mem i v := by
  refine ⟨?_,fun h => ⟨n,v,t,e,h⟩⟩
  rintro ⟨m,w,b,u,h⟩
  obtain rfl := sample_unique t b
  obtain ⟨k,a,l⟩ := s _ hn
  obtain ⟨_,_,_,p⟩ := term_total l a x
  rwa [(p _ e).trans (p _ u).symm]

theorem modulus (s : Stream M r) (a : M.mem j M.omega) (b : M.mem i M.omega) :
    ∃ k, M.mem k M.omega ∧ ∀ x y, MatchesWord M x y k →
      (Bit M M.omega (C M) r j x i ↔ Bit M M.omega (C M) r j y i) := by
  obtain ⟨n,t,hn,_⟩ := sample a b
  obtain ⟨k,w,m⟩ := s _ hn
  refine ⟨k,w,?_⟩
  intro x y u
  obtain ⟨_,e,_⟩ := term_total m w x
  exact (evaluate s t hn e).trans (evaluate s t hn (term_local m e u)).symm

end IU13B.ModelBT.Wadge.Rank.Successor
