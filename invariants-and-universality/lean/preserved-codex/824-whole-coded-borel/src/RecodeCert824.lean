import RecodeRows824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
open IU16410 IU823FO IU821FO IU8111 IU8111DC.Packed IU824Pick
noncomputable section
namespace Brief824.Degree.ConeMachine
universe u
variable {M : Model.{u}} (h : ZF M.toSets)
variable {Γ : Type u} {A : Ctx M Γ} {a : Γ → Real M} {i : Γ → N M} {s : Γ → M.obj}
variable {H K W E T r f : M.obj} {side : Bool}

variable {x y : Real M} {n j : N M}

theorem playerIndex_mono (side : Bool) (l : playerIndex side j ≤ playerIndex side n) : j ≤ n := by
  refine (total j n).resolve_right ?_
  intro t
  have a := IU823FO.trans (IU823FO.next (ev n)) (evlt t)
  cases side
  · exact nlt l (ss.mpr a)
  · exact nlt l a

theorem otherIndex_lt (side : Bool) (l : playerIndex (!side) j ≤ playerIndex side n) :
    j < limit side n := by
  cases side
  · apply ltS.mpr
    exact (total j n).resolve_right (fun t => nlt l (evlt t))
  · refine (split_lt j n).resolve_right ?_
    intro t
    rcases t with rfl|g
    · exact nlt l (IU823FO.next _)
    · exact nlt l (IU823FO.trans (IU823FO.next (ev n))
        (IU823FO.trans (evlt g) (IU823FO.next (ev j))))

theorem index_cases (side : Bool) (i : N M) :
    ∃ j, i = playerIndex side j ∨ i = playerIndex (!side) j := by
  obtain ⟨j,e⟩ := parity i
  cases side
  · exact ⟨j,e.symm⟩
  · exact ⟨j,e⟩

theorem other_bit (side : Bool) (x : Real M) (n : N M) :
    bit (tape (otherStream side x)) n = bit x (playerIndex (!side) n) :=
  ((otherStream_inside side x).bit_tape n).trans (bit_bool _ _)

theorem recQuery_bound (d : addresses h W H K) (x : Real M) (side : Bool) (n : N M) :
    ∃ l : N M, ∀ i : N M, i < n → ∃ j, query H K x (playerIndex side i) j ∧ j < l := by
  apply D.ind (r:=fun m => ∃ l : N M, ∀ i, i < m → ∃ j, query H K x (playerIndex side i) j ∧ j < l) _ _ _ n
  · apply D.exN
    apply D.allN
    let m := (Num.norm (V.root M)).up.up
    let l := (Num.norm (V.last (base M))).up
    let i := Num.norm (V.last (base M).up)
    apply D.imp (i.lt m)
    apply D.exN
    let j := Num.norm (V.last (base M).up.up)
    exact (queryD H K (RV.const x) (positionD side i.up) j).and (j.lt l.up)
  · exact ⟨0,fun i v => False.elim (lt0 i v)⟩
  rintro i ⟨l,u⟩
  obtain ⟨j,b⟩ := query_total h d x (playerIndex side i)
  refine ⟨S (plus l j),?_⟩
  intro k e
  rcases ltS.mp e with rfl|v
  · exact ⟨j,b,ltS.mpr (leQ _ _)⟩
  obtain ⟨p,r,t⟩ := u k v
  exact ⟨p,r,ltS.mpr (ll (le_of_lt t) (leP _ _))⟩

theorem recQuery_hit (d : addresses h W H K) (dt : Game.describes h W r T)
    (rr : real M.toSets r) (t : Game.turns M.toSets E)
    (o : Game.obeys M.toSets E T (binary x) side) (a : bit x (playerIndex side n) = 1) :
    tableHit H K side (node (tape (otherStream side x)) (limit side n)) r := by
  obtain ⟨l,f⟩ := recQuery_bound h d x side (S n)
  obtain ⟨u,m,b⟩ := Game.initial h rr ⟨_,l.ok⟩
  refine ⟨u,_,l.ok,m,b,x,n,rfl,?_,a⟩
  intro i e
  obtain ⟨j,q,v⟩ := f i (ltS.mpr e)
  refine ⟨j,q,?_⟩
  have z := query_read h d dt t o (n:=i) (fun _ _ => rfl) q
  rw [← z,b _ v]
  exact (m.2 _ v).2

theorem recQuery_faithful (d : addresses h W H K) (dt : Game.describes h W r T)
    (t : Game.turns M.toSets E) (o : Game.obeys M.toSets E T (binary x) side)
    (v : tableHit H K side (node (tape (otherStream side x)) (limit side n)) r) :
    bit x (playerIndex side n) = 1 := by
  obtain ⟨u,l,_,m,b,y,k,e,p,a⟩ := v
  obtain ⟨w,g⟩ := node_inj _ _ _ _ e
  obtain rfl := limit_inj side w
  have c : Agree x y (S (playerIndex side n)) := by
    refine D.ind (r:=fun i => i ≤ S (playerIndex side n) → Agree x y i) ?_ ?_ ?_
      _ (IU823FO.refl _)
    · let i := Num.norm (V.root M)
      exact (i.le (Num.const _)).imp (agreeD (RV.const _) (RV.const _) i)
    · exact fun _ i r => False.elim (lt0 i r)
    intro i ih ii
    have gi := ih (ll (.inr (IU823FO.next _)) ii)
    have z := ltS.mp (Sle.mp ii)
    intro j v
    rcases ltS.mp v with rfl|l'
    · obtain ⟨a,rfl|rfl⟩ := index_cases side j
      · obtain ⟨q,qy,v'⟩ := p a (playerIndex_mono side z)
        have d' := query_read h d dt t o gi qy
        obtain ⟨h1,h2⟩ := h.fmap m v'
        exact N.ext (d'.symm.trans ((b _ h1).trans h2))
      · have e' := g a (otherIndex_lt side z)
        rw [other_bit,other_bit] at e'
        exact e'
    exact gi j l'
  exact (c _ (IU823FO.next _)).trans a

end Brief824.Degree.ConeMachine
