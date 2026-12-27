import IU13BEmbClosed
import IU13BEmbEvalTotal
import IU11121Extensional

/-! The complete equality rows on a transitive domain are unique on
valid conditions. The induction descends through the active children
of the first name, using symmetry for the reversed matching step. -/
namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU11121.Extension IU11121.Forcing
open IU16410.CohenRealization.BinaryNames (Row dRow)
open Emb.Eval (Child minimal_child)
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
variable {C : Presentation P} {W T p x y : M.obj}

theorem CompleteRows.flip_row (h : CompleteRows C W T)
    (v : P.valid p) (mx : M.mem x W) (my : M.mem y W) :
    M.atPair T p (M.ordered x y) ↔ M.atPair T p (M.ordered y x) := by
  rw [h p x y v mx my,h p y x v my mx]
  exact ⟨fun r => ⟨r.2,r.1⟩,fun r => ⟨r.2,r.1⟩⟩

theorem child_step_iff (C : Presentation P)
    (child : ∀ a b, Child M C.carrier x a → Child M C.carrier y b →
      ∀ r, P.valid r → (M.atPair T r (M.ordered a b) ↔ Bisim M C.edges r a b)) :
    Step M C.edges T p x y ↔ Forward P (Bisim M C.edges) p x y := by
  have active {q a z : M.obj} (e : Entry P q a z) : Child M C.carrier z a := by
    obtain ⟨s,l,m⟩ := e
    exact ⟨s,(C.valid _).mpr l.2.1,m⟩
  rw [step_iff C T]
  constructor
  · intro h q a l e
    obtain ⟨r,b,k,d,u⟩ := h q a l e
    exact ⟨r,b,k,d,(child a b (active e) (active d) r k.1).mp u.2⟩
  · intro h q a l e
    obtain ⟨r,b,k,d,u⟩ := h q a l e
    exact ⟨r,b,k,d,k.1,(child a b (active e) (active d) r k.1).mpr u⟩

theorem CompleteRows.bisim (h : CompleteRows C W T) (t : M.isTrans W)
    {p x y : M.obj} (v : P.valid p) (mx : M.mem x W) (my : M.mem y W) :
    M.atPair T p (M.ordered x y) ↔ Bisim M C.edges p x y := by
  obtain ⟨E,cut⟩ := M.cut W (push C.carrier (push W (push T (M.env C.edges))))
    (fun s => ∃ q b, M.mem q (s 1) ∧ M.mem b (s 2) ∧
      ¬ (Row M (s 3) q (s 0) b ↔ Bisim M (s 4) q (s 0) b))
    (by repeat first | apply dBisim | apply dRow | apply D.some | apply D.both |
          apply D.atom | apply D.neg | apply D.iff)
  change ∀ z, M.mem z E ↔ M.mem z W ∧ ∃ q b, M.mem q C.carrier ∧ M.mem b W ∧
    ¬ (M.atPair T q (M.ordered z b) ↔ Bisim M C.edges q z b) at cut
  apply Classical.byContradiction
  intro k
  obtain ⟨a,ma,low⟩ := minimal_child t (fun _ e => ((cut _).mp e).1)
    ((cut _).mpr ⟨mx,p,y,(C.valid _).mpr v,my,k⟩) C.carrier
  obtain ⟨aw,q,b,c,bw,bad⟩ := (cut _).mp ma
  have vq := (C.valid _).mp c
  have left (i j) (u : Child M C.carrier a i) (d : Child M C.carrier b j)
      (r) (vr : P.valid r) : M.atPair T r (M.ordered i j) ↔ Bisim M C.edges r i j :=
    Classical.byContradiction fun e => low i u ((cut _).mpr
      ⟨u.inside t aw,r,j,(C.valid _).mpr vr,d.inside t bw,e⟩)
  have right (j i) (d : Child M C.carrier b j) (u : Child M C.carrier a i)
      (r) (vr : P.valid r) : M.atPair T r (M.ordered j i) ↔ Bisim M C.edges r j i := by
    rw [h.flip_row vr (d.inside t bw) (u.inside t aw),left i j u d r vr]
    exact ⟨symmetric C vr,symmetric C vr⟩
  apply bad
  rw [h q a b vq aw bw,child_step_iff C left,child_step_iff C right]
  exact ⟨fun e => close C vq e.1 e.2,bisim_step C vq⟩

end IU13B1.Large
