import I8111Limit

/-! Actual projection graphs from the limit to every stage. Their fibers are singletons in the fixed range. -/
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

variable {ac : Brief824.Relative.choice M.toSets} {sys : System T k E A}


def column (A h : M.obj) := pick M.empty (fun b =>
  Nodes (M:=M) A (lengthAt M (letters A) h) b ∧ write M b (lengthAt M (letters A) h).v = h)

def coord (A : M.obj) (i : N M) := draw M (positions A) (fun h => atRow (column A h) i)

theorem columnD (A : M.obj) (a : V C u) : V C (fun t => column (M:=M) A (u t)) := by
  let l := lengthD (V.const (letters (M:=M) A)) a
  apply V.pick (r:=fun i b => Nodes A (lengthAt M (letters A) (u i)) b ∧
    write M b (lengthAt M (letters A) (u i)).v = u i) (V.const _)
  exact (nodesD A l.up (V.last C)).and ((writeD (V.last C) l.up.v).eq a.up)

theorem coordD (A : M.obj) (m : Num C i) : V C (fun j => coord A (i j)) :=
  drawD (F:=fun j h => atRow (column A h) (i j)) (V.const _) ((columnD A (V.last C)).rd m.up.v)

theorem Nodes.read (v : Nodes A n b) (d : System T k E A) (i : N M) :
    IU823FO.read M (coord A i) (Tower.write M b n.v) = atRow b i := by
  have m := (positions_iff d _).mpr ⟨_,_,v,rfl⟩
  have t : Exact M (positions A) (fun h => atRow (column A h) i) (coord A i) := draw_spec (positions A) ((columnD A (V.root M)).rd (V.const i.v))
  have u : column A (Tower.write M b n.v) = b := by
    rw [column,(v.write d).length]
    apply pick_spec (p:=fun y => Nodes A n y ∧ Tower.write M y n.v = Tower.write M b n.v) ⟨v,rfl⟩
    exact fun _ h => h.1.injective v h.2
  rw [t.get m,u]

theorem coordinate (sys : System T k E A) (ac : Brief824.Relative.choice M.toSets) (i : N M) :
    Projection (limit sys ac) (stage A i) (coord A i) := by
  have t : Exact M (positions A) (fun h => atRow (column A h) i) (coord A i) := draw_spec (positions A) ((columnD A (V.root M)).rd (V.const i.v))
  refine ⟨t.maps ?_,?_,?_⟩
  · intro h m
    rw [← t.get m]
    obtain ⟨n,b,v,rfl⟩ := (positions_iff sys _).mp m
    rw [v.read sys]
    exact (v.2 i).1.1
  · intro h m
    obtain ⟨n,b,v,rfl⟩ := (positions_iff sys _).mp m
    rw [v.read sys,(v.2 i).1.2]
    exact (v.write sys).length.symm
  intro h m j l
  obtain ⟨n,b,v,rfl⟩ := (positions_iff sys _).mp m
  have e : depth (limit sys ac) (write M b n.v) = n := (v.write sys).length
  rw [e] at l
  rw [v.read sys,v.truncate sys l,(v.shorten sys l).read sys,(shorten_spec _ _ _).2]

theorem compatible (sys : System T k E A) (i : N M) (v : M.mem h (positions (M:=M) A)) :
    read M (arrow A i) (read M (coord A (S i)) h) = read M (coord A i) h := by
  obtain ⟨_,_,u,rfl⟩ := (positions_iff sys _).mp v
  rw [u.read sys,u.read sys]
  exact (u.2 i).2

theorem coord_inverse (sys : System T k E A) (ac : Brief824.Relative.choice M.toSets) (i : N M) :
    inverseAt (limit sys ac) (stage A i) (coord A i) (plus k i) := by
  intro h v l
  obtain ⟨b,t,u⟩ := (sys.diagram l).through ac (refl _) ⟨v,rfl⟩
  refine ⟨write M b (depth (stage A i) h).v,(positions_iff sys _).mpr ⟨_,b,t,rfl⟩,(Nodes.read t sys i).trans u,?_⟩
  intro y e q
  obtain ⟨n,g,w,rfl⟩ := (positions_iff sys _).mp e
  rw [w.read sys] at q
  have a := (w.2 i).1.2
  rw [q] at a
  subst n
  rw [(sys.diagram l).ext (refl _) w t (q.trans u.symm)]

end IU8111DC.TreeGame.Challenge.Tower
