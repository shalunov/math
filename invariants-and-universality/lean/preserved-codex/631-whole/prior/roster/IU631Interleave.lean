import IU631Slots
open IU16410 IU823FO
noncomputable section
namespace IU631FO
universe u
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3200
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {x y z : Γ → Real M} {i j k : Γ → N M}
variable {a b c d : Γ → M.obj}


def Weave (p : N M) (x y : Real M) :=
  ∀ s, Used p s → ∀ i, M.mem (cp s i).v x.v ↔ M.mem ((layout p).key s i).v y.v

theorem weaveD (p : N M) (hx : RV A x) (hy : RV A y) :
    D A (fun t => Weave p (x t) (y t)) := by
  unfold Weave
  apply D.allN
  apply D.imp (usedD (Num.const _) (Num.norm (V.last _)))
  apply D.allN
  have n := Num.norm (V.last A)
  have m := Num.norm (V.last A.up)
  exact ((n.up.cp m).v.mem hx.up.up.v).iff (((layout p).numeric n.up m).v.mem hy.up.up.v)

theorem interleave (p : N M) (x : Real M) : ∃ y, Weave p x y := by
  let R := fun t => ∃ s i, Used p s ∧ ((layout p).key s i).v = t ∧ M.mem (cp s i).v x.v
  have d : D (base M) R := by
    unfold R
    repeat' first | with_reducible apply (layout p).numeric | cat1
  obtain ⟨a,h⟩ := sep M.omega d
  refine ⟨⟨a,fun t ht => ((h t).mp ht).1⟩,?_⟩
  intro s hs i
  rw [h]
  constructor
  · exact fun z => ⟨((layout p).key s i).ok,s,i,hs,rfl,z⟩
  · rintro ⟨_,t,j,ht,e,g⟩
    obtain ⟨rfl,rfl⟩ := (layout p).bij _ _ _ _ ht hs (N.ext e)
    exact g

theorem deinterleave (p : N M) (y : Real M) : ∃ x, Weave p x y := by
  let R := fun t => ∃ s i, (cp s i).v = t ∧ M.mem ((layout p).key s i).v y.v
  have d : D (base M) R := by
    unfold R
    repeat' first | with_reducible apply (layout p).numeric | cat1
  obtain ⟨a,h⟩ := sep M.omega d
  refine ⟨⟨a,fun t ht => ((h t).mp ht).1⟩,?_⟩
  intro s _ i
  rw [h]
  constructor
  · rintro ⟨_,t,j,e,g⟩
    obtain ⟨rfl,rfl⟩ := cp_inj (N.ext e)
    exact g
  · exact fun z => ⟨(cp s i).ok,s,i,rfl,z⟩

variable {p : N M} {X X' Y Y' : Real M}
def PrefixEq (n : N M) (x y : Real M) :=
  ∀ i : N M, i < n → (M.mem i.v x.v ↔ M.mem i.v y.v)

theorem prefixOut (u : Weave p X Y) (v : Weave p X' Y') {n : N M}
    (h : Agree p n X X') : PrefixEq n Y Y' := by
  intro k hk
  obtain ⟨s,i,hs,rfl⟩ := (layout p).onto k
  rw [← u _ hs,← v _ hs]
  exact h _ hs i (llt ((layout p).later _ _) hk)

theorem prefixIn (p n : N M) :
    ∃ m, ∀ X X' Y Y', Weave p X Y → Weave p X' Y' → PrefixEq m Y Y' → Agree p n X X' := by
  obtain ⟨m,e⟩ := (layout p).bounded n
  refine ⟨m,?_⟩
  intro x x' y y' u v b s hs i hi
  rw [u _ hs,v _ hs]
  exact b _ (e _ _ hi)

theorem twinIn (u : Weave p X Y) (v : Weave p X' Y') (t : Tail Y Y') : Twin p X X' := by
  obtain ⟨n,h⟩ := t
  intro s hs
  refine ⟨n,?_⟩
  intro i hi
  rw [atCol,atCol,bitIff,u _ hs,v _ hs,← bitIff]
  exact h _ (ll hi ((layout p).later _ _))

theorem packedUnique (u : Weave p X Y) (v : Weave p X Y') : Y = Y' := by
  apply Real.by_bit
  intro i
  rw [bitIff]
  exact prefixOut u v (n:=S i) (fun _ _ _ _ => Iff.rfl) i (next _)
end IU631FO
