import WeftBorelCircuit
import IU13BProjBaire
import IU13BRankRanks

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000

namespace IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective

variable {M : ZFCModel.{0}}

structure Codebook (M : ZFCModel.{0}) (A I z B D : M.obj) : Prop where
  idx : M.Map I A M.omega
  idxInj : M.InjOn I A
  zeroNat : M.mem z M.omega
  bits : M.Map B M.omega M.omega
  children : M.Map D M.omega M.omega
  injectBits : M.InjOn B M.omega
  injectChildren : M.InjOn D M.omega
  different : ∀ i j, M.mem i M.omega → M.mem j M.omega → M.app B i ≠ M.app D j
  bitNeg : ∀ i, M.mem i M.omega → M.app B i ≠ z
  childNeg : ∀ i, M.mem i M.omega → M.app D i ≠ z

private theorem tag_map {p a : M.obj} (pa : Pairing M p) (an : M.mem a M.omega) :
    ∃ U, M.Map U M.omega M.omega ∧
      ∀ n, M.mem n M.omega → M.app U n = M.app p (M.ordered a n) := by
  obtain ⟨P,pp,pm,_⟩ := pa
  obtain ⟨U,r⟩ := M.relate M.omega M.omega (push p (M.env a))
    (fun s => ∃ q, q = M.ordered (s 3) (s 0) ∧ M.atPair (s 2) q (s 1)) (by sets16410)
  change M.Rel M.omega M.omega U (fun n b => ∃ q, q = M.ordered a n ∧ M.atPair p q b) at r
  have rNew : M.Rel M.omega M.omega U (fun n b => M.atPair p (M.ordered a n) b) :=
    ⟨r.1,fun n b hn hb => (r.2 _ _ hn hb).trans
      ⟨by rintro ⟨_,rfl,h⟩; exact h,fun h => ⟨_,rfl,h⟩⟩⟩
  obtain ⟨m,reads⟩ := rNew.map (fun n nn => by
    have pk := (pp _).mpr ⟨a,n,an,nn,rfl⟩
    exact ⟨_,(pm.2 _ pk).1,(pm.2 _ pk).2,fun w _ ww => (map_at pm ww).symm⟩)
  exact ⟨U,m,fun n nn => (map_at pm (reads _ nn)).symm⟩

/-- The certificate code alphabet is produced by internal Separation and
the model's own natural pairing, not by an exterior enumeration. -/
theorem codebook_exists {A : M.obj} (small : M.AtMost A M.omega) :
    ∃ I z B D, Codebook M A I z B D := by
  obtain ⟨I,im,ii⟩ := small
  obtain ⟨p,pa⟩ := pairing_exists M
  have en := M.laws.infinity.1.1
  have on := M.laws.infinity.1.2 _ en
  have tn := M.laws.infinity.1.2 _ on
  obtain ⟨B,bm,br⟩ := tag_map pa on
  obtain ⟨D,dm,dr⟩ := tag_map pa tn
  obtain ⟨P,pp,pm,pi⟩ := pa
  have pn (x y : M.obj) (hx : M.mem x M.omega) (hy : M.mem y M.omega) :
      M.mem (M.ordered x y) P := (pp _).mpr ⟨x,y,hx,hy,rfl⟩
  have inv {a b n m : M.obj} (an : M.mem a M.omega) (bn : M.mem b M.omega)
      (nn : M.mem n M.omega) (mn : M.mem m M.omega)
      (e : M.app p (M.ordered a n) = M.app p (M.ordered b m)) : a = b ∧ n = m :=
    ordered_inj (M := M) (pi _ _ (pn _ _ an nn) (pn _ _ bn mn) e)
  have neOneTwo : M.one ≠ M.two := fun e => M.succ_ne _ (M.succ_inj on en e.symm)
  refine ⟨I,_,B,D,⟨im,ii,(pm.2 _ (pn _ _ en en)).1,bm,dm,?_ ,?_ ,?_ ,?_ ,?_⟩⟩
  · intro i j iw jw e
    exact (inv on on iw jw ((br _ iw).symm.trans (e.trans (br _ jw)))).2
  · intro i j iw jw e
    exact (inv tn tn iw jw ((dr _ iw).symm.trans (e.trans (dr _ jw)))).2
  · intro i j iw jw e
    exact neOneTwo (inv on tn iw jw ((br _ iw).symm.trans (e.trans (dr _ jw)))).1
  · intro i iw e
    exact M.succ_ne _ (inv on en iw en ((br _ iw).symm.trans e)).1
  · intro i iw e
    exact M.succ_ne _ (inv tn en iw en ((dr _ iw).symm.trans e)).1

variable {A L K I z B D t b x v : M.obj}

def Read (M : ZFCModel.{0}) (I b x v : M.obj) :=
  ∃ i, M.atPair I x i ∧ M.atPair b i v

/-- A FALSE certificate selects one actual active input bit or one
actual TRUE child. Every index is an original model natural. -/
def Rejects (M : ZFCModel.{0}) (A L K I z B D t b x v : M.obj) :=
  (∃ n, M.mem n t ∧ M.atPair K x n ∧ M.atPair B n v) ∨
  ∃ y j, M.mem y A ∧ M.atPair L x y ∧ M.atPair I y j ∧ M.atPair D j v ∧ Read M I b y z

def Clear (M : ZFCModel.{0}) (A L K I z t b x : M.obj) :=
  (¬∃ n, M.mem n t ∧ M.atPair K x n) ∧
  ¬∃ y, M.mem y A ∧ M.atPair L x y ∧ Read M I b y z

def Valid (M : ZFCModel.{0}) (A L K I z B D t b : M.obj) :=
  ∀ x, M.mem x A → ∀ u, Read M I b x u →
    (u = z → Clear M A L K I z t b x) ∧ (u ≠ z → Rejects M A L K I z B D t b x u)

theorem read_at (c : Codebook M A I z B D) (bm : M.Map b M.omega M.omega)
    (hx : M.mem x A) : Read M I b x v ↔ M.app b (M.app I x) = v := by
  constructor
  · rintro ⟨j,ij,bj⟩
    rw [map_at c.idx ij,map_at bm bj]
  · intro e
    exact ⟨_,(c.idx.2 _ hx).2,e ▸ (bm.2 _ (c.idx.2 _ hx).1).2⟩

end IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
