import IU611MartinLift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
open IU16410
noncomputable section
namespace IU611.Martin
universe u
open IU611.L
variable {M : Sets.{u}} [z : ZF M] {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}


variable {u : M.obj}

def ReadsGraph (M : Sets.{u}) (c r u d b l f n : M.obj) :=
  RelationParameter M c r u ∧ Packet M u d b l f n ∧ SyntaxTree M d b l f n

theorem codedRelation (ad : ADPlus M) (hc : Cantor M c) (r : M.obj) :
    ∃ u d b l f n, ReadsGraph M c r u d b l f n := by
  obtain ⟨b,hb⟩ := powerMaps M.omega M.omega
  obtain ⟨a,ha⟩ := separate b
    (P:=fun w => ∃ x y, M.mem x c ∧ M.mem y c ∧ Zip M x y w ∧ M.atPair r x y)
    (by repeat' first | apply D.zip | foStep)
  obtain ⟨_,_,_,_,_,tree,code⟩ := ad.borel a (fun x hx => (hb _).mp ((ha _).mp hx).1)
  obtain ⟨_,ou,p⟩ := packetOfTree tree
  refine ⟨_,_,_,_,_,_,⟨ou,fun x y hx hy w zw => ?_⟩,p,tree⟩
  rw [CodeFor.decoded ⟨tree,code⟩ p.tree zw.1,ha,and_iff_right ((hb _).mpr zw.1)]
  constructor
  · rintro ⟨_,_,h,k,g,e⟩
    obtain ⟨rfl,rfl⟩ := zw.inj g ((hc _).mp hx) ((hc _).mp hy) ((hc _).mp h) ((hc _).mp k)
    exact e
  exact fun e => ⟨_,_,hx,hy,zw,e⟩

theorem ReadsGraph.correct (h : ReadsGraph M c r u d b l f n) (hx : M.mem x c)
    (hy : M.mem y c) (zw : Zip M x y w) (ev : Evaluation M d b l f n w v) :
    M.mem M.empty v ↔ M.atPair r x y := by
  rw [←h.1.2 _ _ hx hy _ zw]
  refine ⟨fun l => ⟨_,_,_,_,_,_,h.2.2.1,h.2.1.tree,ev,l⟩,?_⟩
  rintro ⟨_,_,_,_,_,_,o,g,e,l⟩
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h.2.1.tree.unique h.2.2.1 o g
  obtain rfl := evaluationUnique h.2.2 ev e
  exact l

theorem treeGraph (c : M.obj) (tree : SyntaxTree M d b l f n) :
    ∃ r, Square M r c ∧ ∀ x y, M.mem x c → M.mem y c →
      (M.atPair r x y ↔ ∃ w v, Zip M x y w ∧ Evaluation M d b l f n w v ∧ M.mem M.empty v) := by
  apply binarySet
  apply D.binary
  repeat' first | apply D.zip | apply D.treeEval | foStep
  exact fun _ => tree.2.2.2.2.2.2.2.1

variable {N : Sets.{u}} [zn : ZF N] {J : Inclusion N M} {C R X : N.obj}

def Restricts {N M : Sets.{u}} (J : Inclusion N M) (c r : M.obj) (C R : N.obj) :=
  Cantor N C ∧ Square N R C ∧
    (∀ x, N.mem x C ↔ M.mem (J.up x) c) ∧
    ∀ x y, N.mem x C → N.mem y C → (N.atPair R x y ↔ M.atPair r (J.up x) (J.up y))

theorem cantorIff (J : Inclusion N M) (hc : Cantor M c) (hC : Cantor N C) (X : N.obj) :
    N.mem X C ↔ M.mem (J.up X) c := by
  rw [hC,hc,←J.omega,←twoUp J]
  exact ⟨J.mapUp,J.mapDown⟩

theorem localGraph (hc : Cantor M c) (h : ReadsGraph M c r u d b l f n)
    (ht : M.isTrans t) (hu : Inner M t u) :
    ∃ C R, Restricts (inc ht) c r C R := by
  let N := model ht
  haveI : ZF N := modelZF ht
  let J := inc ht
  obtain ⟨od,hb,hl,hf,hn⟩ := h.2.1.inside ht hu h.2.2.1
  have inner : SyntaxTree N ⟨d,od⟩ ⟨b,hb⟩ ⟨l,hl⟩ ⟨f,hf⟩ ⟨n,hn⟩ :=
    treeDown (j:=J) h.2.2 (graphBack (J:=J) h.2.2.2.2.2.2.2.2.2.1)
  obtain ⟨C,hC⟩ := powerMaps (M:=N) N.omega N.two
  obtain ⟨R,q,k⟩ := treeGraph C inner
  have m := cantorIff J hc (C:=C) hC
  refine ⟨C,R,hC,q,m,?_⟩
  intro x y hx hy
  have mx := (hC _).mp hx
  have my := (hC _).mp hy
  have correct (w v) (zw : Zip N x y w)
      (ev : Evaluation N ⟨d,od⟩ ⟨b,hb⟩ ⟨l,hl⟩ ⟨f,hf⟩ ⟨n,hn⟩ w v) :
      N.mem N.empty v ↔ M.atPair r (J.up x) (J.up y) := by
    rw [←J.mem,J.empty]
    exact h.correct ((m _).mp hx) ((m _).mp hy) (zipUp (J:=J) mx my zw)
      (evaluationUp (J:=J) inner.2.2.2.2.2.2.2.1 ev)
  rw [k x y hx hy]
  constructor
  · rintro ⟨_,_,zw,ev,l⟩
    exact (correct _ _ zw ev).mp l
  intro e
  obtain ⟨w,zw⟩ := zipExists mx my
  obtain ⟨_,ev⟩ := evaluationExists inner w
  exact ⟨_,_,zw,ev,(correct _ _ zw ev).mpr e⟩

end IU611.Martin
