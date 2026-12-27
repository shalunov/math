import I8111Coordinate

/-! The map of restricted strategies induced by a projection that is bijective up to a specified level. -/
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


def Natural (T : Tree M) (r : Prop) (G : M.obj) (n : N M) (s t : M.obj) :=
  ∀ z, M.mem z (turns T r n.v) →
    read M G (snoc z (depth T z) (read M s z)) =
      snoc (read M G z) (depth T z) (read M t (read M G z))

theorem naturalD (T : Tree M) (r : Prop) (a : V C u) (b : Num C i) (x : V C v) (y : V C d) :
    D C (fun j => Natural T r (u j) (i j) (v j) (d j)) := by
  let z := V.last C
  let h := a.up.rd z
  let n := depthD T z
  apply D.all
  exact (z.mem (turnsD T r b.v).up).imp
    ((a.up.rd (snocD z n (x.up.rd z))).eq (snocD h n (y.up.rd h)))

theorem onto_turn (a : Projection T T₀ G) (v : inverseAt T T₀ G m)
    (e : n ≤ m) (p : M.mem h (turns T₀ r n.v)) :
    ∃ z, M.mem z (turns T r n.v) ∧ read M G z = h ∧
      ∀ y, M.mem y T.nodes → read M G y = h → y = z := by
  obtain ⟨u,t,l⟩ := (turns_iff _ _ _ _).mp p
  obtain ⟨z,h,b,w⟩ := v _ u (le_of_lt (tll l e))
  exact ⟨_,(turns_iff _ _ _ _).mpr ⟨h,by rw [← a.length _ h,b]; exact t,
    by rw [← a.length _ h,b]; exact l⟩,b,w⟩

theorem natural_unique (a : Projection T T₀ G) (v : inverseAt T T₀ G m)
    (e : n ≤ m) (b : Legal T₀ r n.v t) (d : Legal T₀ r n.v q)
    (u : Natural T r G n s t) (w : Natural T r G n s q) : t = q := by
  apply b.1.ext d.1
  intro h p
  obtain ⟨z,j,rfl,_⟩ := onto_turn a v e p
  have g := congrArg (fun y => read M y (depth T z).v) ((u z j).symm.trans (w z j))
  rwa [snoc_last,snoc_last] at g

theorem natural_exists (a : Projection T T₀ G) (v : inverseAt T T₀ G m)
    (e : n ≤ m) (b : Legal T r n.v s) :
    ∃ t, Legal T₀ r n.v t ∧ Natural T r G n s t := by
  let back := fun h => pick M.empty (fun z => M.mem z T.nodes ∧ read M G z = h)
  let act := fun z => read M (read M G (snoc z (depth T z) (read M s z))) (depth T z).v
  have backD : V (base M) back := by
    apply V.pick (r:=fun h z => M.mem z T.nodes ∧ read M G z = h) (V.const _)
    let z := V.last (base M)
    exact (z.mem (V.const _)).and (((V.const _).rd z).eq (V.root M).up)
  have d := draw_spec (turns T₀ r n.v) (F:=fun h => act (back h))
    (((V.const G).rd (snocD backD (depthD T backD) ((V.const s).rd backD))).rd (depthD T backD).v)
  have atZ (z) (h : M.mem z (turns T r n.v)) : back (read M G z) = z := by
    have u := ((turns_iff _ _ _ _).mp h).1
    obtain ⟨_,_,_,w⟩ := onto_turn a v e (projected_turn a h)
    exact pick_spec (p:=fun y => M.mem y T.nodes ∧ read M G y = read M G z) ⟨u,rfl⟩
      (fun y p => (w y p.1 p.2).trans (w z u rfl).symm)
  have step (z) (h : M.mem z (turns T r n.v)) :
      M.mem (act z) T₀.alphabet ∧ read M G (snoc z (depth T z) (read M s z)) =
        snoc (read M G z) (depth T z) (act z) := by
    have u := ((turns_iff _ _ _ _).mp h).1
    have t := b.2 _ h
    have l := Phase.next_length u (b.1.2 _ h)
    have f := finite_node (T:=T₀) (a.maps.2 _ t)
    rw [a.length _ t,l] at f
    refine ⟨f.2 _ (next _),?_⟩
    have k := f.split (sub_of_le (refl (S (depth T z))))
    rw [f.cut_self,a.initial _ t _ (by rw [l]; exact le_of_lt (next _)),
      (finite_node (T:=T) u).drop_snoc (b.1.2 _ h)] at k
    exact k
  refine ⟨_,⟨d.maps ?_,?_⟩,?_⟩
  · intro y p
    obtain ⟨z,h,rfl,_⟩ := onto_turn a v e p
    rw [atZ _ h]
    exact (step _ h).1
  · intro y p
    obtain ⟨z,h,rfl,_⟩ := onto_turn a v e p
    rw [d.get p,atZ _ h,a.length _ ((turns_iff _ _ _ _).mp h).1,← (step _ h).2]
    exact a.maps.2 _ (b.2 _ h)
  intro z h
  rw [d.get (projected_turn a h),atZ _ h]
  exact (step _ h).2

end IU8111DC.TreeGame.Challenge.Tower
