import IU13BNativeFrozenFourthBody

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8999997

namespace IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B.ModelBT.Wadge
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective
variable {M : ZFCModel.{0}}

def NREdge (M : ZFCModel.{0}) (A I L i j : M.obj) :=
  ∃ a b, M.mem a A ∧ M.mem b A ∧ M.atPair I a i ∧ M.atPair I b j ∧ M.atPair L a b

def NRKey (M : ZFCModel.{0}) (A I K i j : M.obj) :=
  ∃ a, M.mem a A ∧ M.atPair I a i ∧ M.atPair K a j

def NRNode (M : ZFCModel.{0}) (A I i : M.obj) :=
  ∃ a, M.mem a A ∧ M.atPair I a i

/-- Natural opcode kinds 0 through 6: node, child edge, input wire,
bit code, child code, true tag, root. A single real stores all fields. -/
def NRField (M : ZFCModel.{0}) (A I L K B D z x k i j : M.obj) :=
    (k = M.empty ∧ j = M.empty ∧ NRNode M A I i) ∨
    (k = M.one ∧ NREdge M A I L i j) ∨
    (k = M.two ∧ NRKey M A I K i j) ∨
    (k = M.succ M.two ∧ M.atPair B i j) ∨
    (k = M.succ (M.succ M.two) ∧ M.atPair D i j) ∨
    (k = M.succ (M.succ (M.succ M.two)) ∧ i = z ∧ j = M.empty) ∨
    (k = M.succ (M.succ (M.succ (M.succ M.two))) ∧ j = M.empty ∧ M.atPair I x i)

def NRAddress (M : ZFCModel.{0}) (q k i j u : M.obj) :=
  ∃ a v b, a = M.ordered i j ∧ M.atPair q a v ∧
    b = M.ordered k v ∧ M.atPair q b u

def NRRead (M : ZFCModel.{0}) (q S k i j : M.obj) :=
  ∃ u, M.mem u S ∧ NRAddress M q k i j u

def NRBook (M : ZFCModel.{0}) (q S A I L K B D z x : M.obj) :=
  real M S ∧ ∀ k i j, M.mem k M.omega → M.mem i M.omega → M.mem j M.omega →
    (NRRead M q S k i j ↔ NRField M A I L K B D z x k i j)

theorem nr_address_bounds {q k i j u : M.obj} (p : Pairing M q) (h : NRAddress M q k i j u) :
    M.mem k M.omega ∧ M.mem i M.omega ∧ M.mem j M.omega ∧ M.mem u M.omega := by
  obtain ⟨P,prod,pm,_⟩ := p
  obtain ⟨_,v,_,rfl,iv,rfl,ku⟩ := h
  obtain ⟨a,b,ha,hb,ab⟩ := (prod _).mp (pair_domain pm iv).1
  obtain ⟨c,_,hc,_,cb⟩ := (prod _).mp (pair_domain pm ku).1
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ab
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) cb
  exact ⟨hc,ha,hb,(pair_domain pm ku).2⟩

private theorem nr_address_exists {q k i j : M.obj} (p : Pairing M q)
    (kn : M.mem k M.omega) (in' : M.mem i M.omega) (jn : M.mem j M.omega) :
    ∃ u, M.mem u M.omega ∧ NRAddress M q k i j u := by
  obtain ⟨P,prod,pm,_⟩ := p
  have iv := pm.2 _ ((prod _).mpr ⟨i,j,in',jn,rfl⟩)
  have ku := pm.2 _ ((prod _).mpr ⟨k,_,kn,iv.1,rfl⟩)
  exact ⟨_,ku.1,_,_,_,rfl,iv.2,rfl,ku.2⟩

private theorem nr_address_inj {q k i j k' i' j' u : M.obj} (p : Pairing M q)
    (a : NRAddress M q k i j u) (b : NRAddress M q k' i' j' u) :
    k = k' ∧ i = i' ∧ j = j' := by
  obtain ⟨P,_,pm,pi⟩ := p
  obtain ⟨_,v,_,rfl,iv,rfl,ku⟩ := a
  obtain ⟨_,v',_,rfl,iv',rfl,ku'⟩ := b
  have same {a b c} (g : M.atPair q a c) (h : M.atPair q b c) : a = b :=
    pi _ _ (pair_domain pm g).1 (pair_domain pm h).1
      ((map_at pm g).trans (map_at pm h).symm)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (same ku ku')
  exact ⟨rfl,ordered_inj (M := M) (same iv iv')⟩

/-- Actual Separation produces one finite-arity numerical code real,
not a collection of independently chosen evaluators. -/
theorem native_numeric_nor_book {q A I L K B D z x : M.obj} (p : Pairing M q) :
    ∃ S, NRBook M q S A I L K B D z x := by
  let c := M.succ M.two
  let d := M.succ c
  let t := M.succ d
  let r := M.succ t
  obtain ⟨S,h⟩ := M.cut M.omega
    (push q (push A (push I (push L (push K (push B (push D (push z (push x (push M.empty (push M.one (push M.two (push c (push d (push t (M.env r))))))))))))))))
    (fun s => ∃ k i j, NRAddress M (s 1) k i j (s 0) ∧
      ((k = s 10 ∧ j = s 10 ∧ NRNode M (s 2) (s 3) i) ∨
       (k = s 11 ∧ NREdge M (s 2) (s 3) (s 4) i j) ∨
       (k = s 12 ∧ NRKey M (s 2) (s 3) (s 5) i j) ∨
       (k = s 13 ∧ M.atPair (s 6) i j) ∨
       (k = s 14 ∧ M.atPair (s 7) i j) ∨
       (k = s 15 ∧ i = s 8 ∧ j = s 10) ∨
       (k = s 16 ∧ j = s 10 ∧ M.atPair (s 3) (s 9) i)))
    (by unfold NRAddress NRNode NREdge NRKey; sets16410)
  change ∀ u, M.mem u S ↔ M.mem u M.omega ∧
    ∃ k i j, NRAddress M q k i j u ∧ NRField M A I L K B D z x k i j at h
  refine ⟨S,(M.laws.power_spec _ _).mpr (fun u hu => ((h u).mp hu).1),?_⟩
  intro k i j kn in' jn
  constructor
  · rintro ⟨u,hu,a⟩
    obtain ⟨_,k',i',j',a',kij⟩ := (h u).mp hu
    obtain ⟨rfl,rfl,rfl⟩ := nr_address_inj p a a'
    exact kij
  · intro kij
    obtain ⟨u,un,a⟩ := nr_address_exists p kn in' jn
    exact ⟨u,(h u).mpr ⟨un,k,i,j,a,kij⟩,a⟩

end IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate

