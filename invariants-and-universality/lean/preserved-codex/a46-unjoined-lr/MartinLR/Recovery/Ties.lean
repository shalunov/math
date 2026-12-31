import MartinLR.Recovery.Singleton
import MartinLR.Recovery.Read
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

open RR.Internal.Chart RR.Internal.Consumer
variable {B : Real M}

theorem no_decision_closed (d : Scans x B) (k z : N M) :
    EffectivelyClosed x (fun r => ∀ n, ¬Sees B k z r n) := by
  obtain ⟨T,a,h⟩ := d
  let G := fun i r => ¬ T (ask k z r (lo i)) (hi i)
  have eq : (fun r => ∀ n, ¬Sees B k z r n) = fun r => ∀ i, G i r := by
    funext r
    apply propext
    constructor
    · exact fun f i w => f _ ((h _).mpr ⟨_,w⟩)
    intro f n p
    obtain ⟨s,t⟩ := (h _).mp p
    specialize f (cp n s)
    unfold G at f
    rw [lo_cp,hi_cp] at f
    exact f t
  rw [eq]
  apply compact_checks (G:=G) ident.left
  · intro i r s v w
    unfold G at *
    rwa [ask,←path_local v]
  have c := Computes.trans (null_le x)
    (askPC (kon k) (kon z) ident.left ident.right.left)
  exact (a.pre (c.pair ident.right.right)).neg.congr fun _ => by simp only [G,lo_cp,hi_cp]

theorem random_regular (p : Coordinates B) (d : Scans x B) (h : MartinLof x r) :
    Regular B r := by
  intro k
  apply Classical.byContradiction
  intro n
  have t : Tied B k r :=
    fun i => ⟨fun a => n (.inl ⟨i,a⟩),fun a => n (.inr ⟨i,a⟩)⟩
  exact random_not_le h (singleton_le
    (ec_inter (no_decision_closed d k 0) (no_decision_closed d k 1))
    ⟨fun i => (t i).1,fun i => (t i).2⟩
    (fun _ q => tie_unique p (fun i => ⟨q.1 i,q.2 i⟩) t))

theorem valid_unique (u : Regular B r) (p : Valid B r c) (q : Valid B r t) : c = t := by
  apply Real.by_bit
  intro i
  rcases u i with ⟨n,h⟩|⟨n,h⟩
  · exact ((p i n).1 h).trans ((q i n).1 h).symm
  exact ((p i n).2 h).trans ((q i n).2 h).symm

theorem name_at (p : Coordinates B) (a : Names B c) (v : Outside (join b c) r)
    (g : Names B (join r t)) : Regular B r ∧ join r t = canonical B r := by
  have q := random_regular p (name_scans p a (join_r _ _)) v.random
  obtain ⟨r',t',e,h⟩ := g
  have u : r = r' := by simpa only [even_join] using congrArg evenPart e
  subst r'
  exact ⟨q,e.trans (congrArg (join r) (valid_unique q h (canonical_valid p r)))⟩

end MartinLR.Recovery
