import I8111ClassDC

/-! Dependent selection of successive fixing covers for an actual model sequence of good events. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Tower
universe u
variable {M : Model.{u}}
open Classical Internal
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T T₀ T₁ : Tree M} {r : Prop} {K : M.obj} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}

variable {R S₀ S₁ : Γ → Tree M} {ι : Γ → N M}
variable {E Z : M.obj}


def pack (i : N M) (T : Tree M) (G x : M.obj) :=
  M.ordered i.v (M.ordered (treeCode T) (M.ordered G x))
def idx (M : Model.{u}) (z : M.obj) := asN M (firstObj M z)
def tree (M : Model.{u}) (z : M.obj) := unpack M (firstObj M (secondObj M z))
def ground (M : Model.{u}) (z : M.obj) := firstObj M (secondObj M (secondObj M z))
def link (M : Model.{u}) (z : M.obj) := secondObj M (secondObj M (secondObj M z))

theorem idxD (a : V C u) : Num C (fun i => idx M (u i)) := Num.norm (IU8111.fstD a)
theorem treeD (a : V C u) : TV C (fun i => tree M (u i)) :=
  unpackD (IU8111.fstD (IU8111.sndD a))
theorem groundD (a : V C u) : V C (fun i => ground M (u i)) :=
  IU8111.fstD (IU8111.sndD (IU8111.sndD a))
theorem linkD (a : V C u) : V C (fun i => link M (u i)) :=
  IU8111.sndD (IU8111.sndD (IU8111.sndD a))

def Valid (T : Tree M) (z : M.obj) := Projection (tree M z) T (ground M z)

def Next (k : N M) (E z y : M.obj) :=
  idx M y = S (idx M z) ∧
  ValidAtLevel (tree M y) (tree M z) (plus k (idx M z)) (link M y) ∧
  ground M y = chain M (tree M y).nodes (firstObj M (link M y)) (ground M z) ∧
  OpensOver (tree M y) (firstObj M (link M y)) (ground M z) (read M E (idx M z).v)

theorem chainD (a : V C u) (b : V C v) (e : V C d) :
    V C (fun i => chain M (u i) (v i) (d i)) :=
  drawD (F:=fun i x => read M (d i) (read M (v i) x)) a (e.up.rd (b.up.rd (V.last _)))

theorem nextD (k : N M) (E : M.obj) : RelationD M (Next k E) := by
  intro Γ C u v a b
  let l := IU8111.fstD (linkD b)
  exact ((idxD b).eq (idxD a).s).and
    (((treeD b).certified (treeD a) (linkD b) ((Num.const k).add (idxD a))).and
      (((groundD b).eq (chainD (treeD b).nodes l (groundD a))).and
        ((treeD b).opens l (groundD a) ((V.const E).rd (idxD a).v))))

theorem next_exists (h : ∀ i : N M, Good T (read M E i.v)) (k : N M) (v : Valid T z) :
    ∃ y, Next k E z y ∧ Valid T y := by
  obtain ⟨R,d,m,b⟩ := h (idx M z) _ _ v (plus k (idx M z))
  refine ⟨pack (S (idx M z)) R (chain M R.nodes d.node (ground M z)) d.code,?_⟩
  simp only [Next,Valid,idx,tree,ground,link,pack,fst_pair,snd_pair,asN_v,unpack_code]
  erw [d.unpack.1]
  exact ⟨⟨trivial,(valid_level _ _ _ _).mpr ⟨d,rfl,m⟩,rfl,b⟩,d.projection.comp v⟩

def atRow (A : M.obj) (i : N M) := read M A i.v
def stage (A : M.obj) (i : N M) := tree M (atRow A i)
def baseMap (A : M.obj) (i : N M) := ground M (atRow A i)
def edge (A : M.obj) (i : N M) := link M (atRow A (S i))

structure System (T : Tree M) (k : N M) (E A : M.obj) : Prop where
  exact : ExactSeq M A
  numbered : ∀ i : N M, idx M (atRow A i) = i
  projects : ∀ i : N M, Projection (stage A i) T (baseMap A i)
  next : ∀ i : N M, Next k E (atRow A i) (atRow A (S i))

theorem exists_system (ac : Brief824.Relative.choice M.toSets)
    (h : ∀ i : N M, Good T (read M E i.v)) (k : N M) (a : Projection T₀ T G) :
    ∃ A, System T k E A ∧ stage A 0 = T₀ ∧ baseMap A 0 = G := by
  have v : Valid T (pack 0 T₀ G M.empty) := by
    simp only [Valid,tree,ground,pack,fst_pair,snd_pair,unpack_code]
    exact a
  obtain ⟨A,t,b,s⟩ := class_dc ac (P:=Valid T)
    (fun x => (treeD x).projection (TV.fixed T) (groundD x))
    (nextD k E) v (fun _ => next_exists h k)
  refine ⟨A,⟨t,?_,fun i => (s i).1,fun i => (s i).2⟩,?_,?_⟩
  · intro i
    apply D.ind (r:=fun j => idx M (atRow A j) = j) _ _ _ i
    · let l := Num.norm (V.root M)
      exact (idxD ((V.const A).rd l.v)).eq l
    · simp only [idx,atRow,b,pack,fst_pair,asN_v]
    intro j ih
    exact (s j).2.1.trans (congrArg S ih)
  · simp only [stage,atRow,b,tree,pack,fst_pair,snd_pair,unpack_code]
  simp only [baseMap,atRow,b,ground,pack,fst_pair,snd_pair]

end IU8111DC.TreeGame.Challenge.Tower
