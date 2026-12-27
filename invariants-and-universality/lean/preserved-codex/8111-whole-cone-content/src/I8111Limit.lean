import I8111Columns

/-! The pruned inverse limit tree constructed by internal Separation. The last column is recovered even at the empty history. -/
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

variable {Φ : N M → M.obj → Prop} {π : N M → M.obj → M.obj}


def positions (A : M.obj) :=
  Chart.part M (words M (letters (M:=M) A))
    (fun h => ∃ n : N M, ∃ b, Nodes A n b ∧ write M b n.v = h)

theorem positions_iff (d : System T k E A) (h : M.obj) :
    M.mem h (positions A) ↔ ∃ n : N M, ∃ b, Nodes A n b ∧ write M b n.v = h := by
  have u : D (base M) (fun h => ∃ n : N M, ∃ b, Nodes A n b ∧ write M b n.v = h) := by
    apply D.exN
    apply D.ex
    let l := (Num.norm (V.last (base M))).up
    let v := V.last (base M).up
    exact (nodesD A l v).and ((writeD v l.v).eq (V.root M).up.up)
  rw [positions,Chart.part_spec u]
  exact ⟨And.right,fun ⟨n,b,t,e⟩ =>
    ⟨(words_iff _ _ _).mpr ⟨n,e ▸ t.write d⟩,n,b,t,e⟩⟩

theorem Nodes.shrink_self (v : Nodes A n b) : Tower.shorten M b n = b := by
  apply seq_ext (shorten_spec _ _ _).1 v.1
  intro i
  have t := (v.2 i).1
  rw [(shorten_spec _ _ _).2,← t.2]
  exact (finite_node (T:=stage A i) t.1).cut_self

theorem Nodes.injective (v : Nodes A n b) (w : Nodes A n g)
    (e : Tower.write M b n.v = Tower.write M g n.v) : b = g := by
  rcases casesN n with rfl|⟨i,rfl⟩
  · apply seq_ext v.1 w.1
    intro j
    have a := (v.2 j).1
    have c := (w.2 j).1
    have u := finite_node (T:=stage A j) a.1
    have t := finite_node (T:=stage A j) c.1
    rw [a.2] at u
    rw [c.2] at t
    exact u.extN t (fun _ h => (lt0 _ h).elim)
  have a := congrArg (fun z => read M z i.v) e
  rwa [write_get _ (next i),write_get _ (next i),v.shrink_self,w.shrink_self] at a

theorem Nodes.extend (v : Nodes A n b) (d : System T k E A)
    (ac : Brief824.Relative.choice M.toSets) :
    ∃ g, Nodes A (S n) g ∧ Tower.shorten M g n = b := by
  let i := S n
  have u := (v.2 i).1
  obtain ⟨x,t,h⟩ := (stage A i).pruned _ u.1
  have l := Phase.next_length u.1 t
  have a := finite_node (T:=stage A i) u.1
  change M.mem (snoc _ (depth (stage A i) (atRow b i)) x) _ at h
  rw [u.2] at h l a
  obtain ⟨g,w,r⟩ := (d.diagram (leQ k i)).through ac (refl _) ⟨h,l⟩
  refine ⟨g,w,(d.diagram (ll (le_of_lt (next n)) (leQ k i))).ext (refl _) (Nodes.shorten w d (le_of_lt (next _))) v ?_⟩
  rw [(shorten_spec _ _ _).2,r,a.drop_snoc t]

def limit (d : System T k E A) (ac : Brief824.Relative.choice M.toSets) : Tree M where
  alphabet := letters A
  nodes := positions A
  finite := by
    intro h a
    obtain ⟨n,_,v,rfl⟩ := (positions_iff d h).mp a
    exact ⟨n,v.write d⟩
  root := by
    obtain ⟨b,t,_⟩ := (d.diagram (zle (plus k 0))).through ac (n:=0) (refl _)
      ⟨(stage A 0).root,(root_map M _).length⟩
    exact (positions_iff d _).mpr ⟨0,b,t,(Nodes.write t d).extN (root_map M M.empty) (fun _ h => (lt0 _ h).elim)⟩
  closed := by
    intro h a m l
    obtain ⟨n,_,v,rfl⟩ := (positions_iff d h).mp a
    rw [(v.write d).length] at l
    exact (positions_iff d _).mpr ⟨m,_,v.shorten d l,(v.truncate d l).symm⟩
  pruned := by
    intro h a
    obtain ⟨n,b,v,rfl⟩ := (positions_iff d h).mp a
    rw [(v.write d).length]
    obtain ⟨g,w,e⟩ := v.extend d ac
    have z := (w.write d).split (sub_of_le (refl (S n)))
    rw [(w.write d).cut_self,w.truncate d (le_of_lt (next n)),e] at z
    exact ⟨_,(w.write d).2 _ (next n),(positions_iff d _).mpr ⟨_,g,w,z⟩⟩

end IU8111DC.TreeGame.Challenge.Tower
