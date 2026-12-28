import IU4102Restricted

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawPayload IU4101ActualRankQueries IU4101OrdinalAlphabet
open IU4101Fusion IU4101Chart IU4101Lock IU4102.Native
open IU4101PhysicalEdgeRows IU4101LimitLocation IU4101PhysicalRecordRestriction
open IU4101PhysicalPacketRoster IU4101PhysicalLookupJoin IU4101RenderedRestrictionWords
noncomputable section
namespace IU4102PreparedSplit
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 15000

variable (s : Setting M) (h : Batch M)
variable {D₀ H d t x k i c c' p p' q q' : M.obj} {m n l r U V' : N M}

theorem link_answer (act : Actual s h D₀) (ia : M.mem i s.P.a)
    (pr : IU4102.succ k i) (d : M.obj) (m l : N M) :
    LinkBit (prepared (bookOf s h) d) i m.v l.v ↔ answer s h d k i m l = 1 := by
  rw [← answer_read s h act ia pr,← succ_mask (P:=s.P) ia pr
    (prepared_mem _ (native_data s h act).2 d) m l]
  constructor
  · rintro ⟨v,⟨f,df,fv⟩,lv⟩
    exact ⟨f,v,df,fv,.inr ⟨⟨k,pr⟩,lv⟩⟩
  rintro ⟨f,v,df,fv,⟨z|lim,_⟩|⟨_,lv⟩⟩
  · exact (z _ (IU4103.succMem pr)).elim
  · exact (lim.2 ⟨k,pr⟩).elim
  exact ⟨v,⟨f,df,fv⟩,lv⟩

theorem restricted_link (act : Actual s h D₀) (ia : M.mem i s.P.a)
    (pr : IU4102.succ k i) (eq : Restricted s H d t k i m n)
    (ok : Over s H d k (hi (term (bookOf s h) d k l)))
    (match' : SameView (bookOf s h) d t k l r) :
    LinkBit (prepared (bookOf s h) d) i m.v l.v ↔ LinkBit (prepared (bookOf s h) t) i n.v r.v := by
  rw [link_answer s h act ia pr,link_answer s h act ia pr,restricted_answer s h eq ok match']

theorem Pairing.link (act : Actual s h D₀) (pair : Pairing s h d t k c c')
    (ia : M.mem i s.P.a) (pr : IU4102.succ k i)
    (eq : Restricted s (shared (bookOf s h) d t k) d t k i m n)
    (sh : SharedIndex c c' l.v r.v) :
    LinkBit (prepared (bookOf s h) d) i m.v l.v ↔ LinkBit (prepared (bookOf s h) t) i n.v r.v := by
  have view := (pair.sharedView l r).mp sh
  exact restricted_link s h act ia pr eq (same_onShared _ view) view

theorem Pairing.linkWithin (act : Actual s h D₀) (pair : Pairing s h d t k c c')
    (ia : M.mem i s.P.a) (pr : IU4102.succ k i)
    (eq : Restricted s (shared (bookOf s h) d t k) d d k i m n)
    (sh : SharedIndex c c l.v l.v) :
    LinkBit (prepared (bookOf s h) d) i m.v l.v ↔ LinkBit (prepared (bookOf s h) d) i n.v l.v := by
  obtain ⟨u,ul,_⟩ := sh
  obtain ⟨v,uv⟩ := IU4103.total pair.second (IU4103.typed pair.first ul).1
  let a : N M := ⟨v,(IU4103.typed pair.second uv).2⟩
  have view := (pair.sharedView l a).mp ⟨_,ul,uv⟩
  exact restricted_link s h act ia pr eq (same_onShared _ view) ⟨rfl,rfl,fun _ _ => rfl⟩

theorem Pairing.classBits (act : Actual s h D₀) (pair : Pairing s h d t k c c')
    (ia : M.mem i s.P.a) (pr : IU4102.succ k i) (gp : IU4103.maps p M.omega M.omega)
    (group : ∀ m n : N M, InGroup p m.v n.v →
      Restricted s (shared (bookOf s h) d t k) d d k i m n) :
    ClassBits (prepared (bookOf s h) d) i c p := by
  rintro m n l ⟨u,mu,nu⟩ ⟨v,vl,vl'⟩
  let a : N M := ⟨m,(IU4103.typed gp mu).1⟩
  let b : N M := ⟨n,(IU4103.typed gp nu).1⟩
  let j : N M := ⟨l,(IU4103.typed pair.first vl).2⟩
  exact Pairing.linkWithin s h act pair ia pr (l:=j) (group a b ⟨_,mu,nu⟩) ⟨_,vl,vl'⟩

theorem Pairing.crossBits (act : Actual s h D₀) (pair : Pairing s h d t k c c')
    (ia : M.mem i s.P.a) (pr : IU4102.succ k i)
    (gp : IU4103.maps p M.omega M.omega) (gp' : IU4103.maps p' M.omega M.omega)
    (group : ∀ m n : N M, MemberPair p p' q q' m.v n.v →
      Restricted s (shared (bookOf s h) d t k) d t k i m n) :
    CrossBits (prepared (bookOf s h) d) (prepared (bookOf s h) t) i c c' p p' q q' := by
  rintro m n l r ⟨u,y,mu,ny,g⟩ ⟨v,vl,vr⟩
  let a : N M := ⟨m,(IU4103.typed gp mu).1⟩
  let b : N M := ⟨n,(IU4103.typed gp' ny).1⟩
  let j : N M := ⟨l,(IU4103.typed pair.first vl).2⟩
  let j' : N M := ⟨r,(IU4103.typed pair.second vr).2⟩
  exact Pairing.link s h act pair ia pr (l:=j) (r:=j') (group a b ⟨_,_,mu,ny,g⟩) ⟨_,vl,vr⟩

/-- Use the least actual slot in an equivalence class, computed by the
internal order on the model's own omega. -/
def firstRestricted (s : Setting M) (H d t k i : M.obj) (m : N M) :=
  pick 0 (Machine.Smallest (Restricted s H d t k i m))

theorem first_restricted_code (H d t k i : M.obj) {a : Γ → N M} (da : Num A a) :
    Num A (fun γ => firstRestricted s H d t k i (a γ)) := by
  unfold firstRestricted Machine.Smallest
  apply Num.pick
  let j := Num.norm (V.last A)
  apply D.and (restricted_code s H d t k i da.up j)
  apply D.allN
  let l := Num.norm (V.last A.up)
  exact (l.lt j.up).imp (restricted_code s H d t k i da.up.up l).neg

theorem first_restricted_spec (ok : ∃ n, Restricted s H d t k i m n) :
    Machine.Smallest (Restricted s H d t k i m) (firstRestricted s H d t k i m) := by
  obtain ⟨j,g⟩ := Machine.least
    (restricted_code s H d t k i (Num.const m) (Num.norm (V.root M))) ok
  unfold firstRestricted
  rw [pick_spec g (fun _ e => Machine.Smallest.eq e g)]
  exact g

theorem first_restricted_eq (hd : M.mem d s.P.X) (ia : M.mem i s.P.a)
    (pr : IU4102.succ k i) (sub : M.sub H (alphabet (bookOf s h) d k)) (m n : N M) :
    firstRestricted s H d d k i m = firstRestricted s H d d k i n ↔ Restricted s H d d k i m n := by
  have least (j : N M) := first_restricted_spec s ⟨j,restricted_refl s hd ia pr H j⟩
  constructor
  · intro eq
    have y := (least m).1
    rw [eq] at y
    exact restricted_trans s h sub y (restricted_symm s (least n).1)
  intro eq
  apply Machine.Smallest.eq _ (least n)
  exact ⟨restricted_trans s h sub (restricted_symm s eq) (least m).1,
    fun j hj je => (least m).2 j hj (restricted_trans s h sub eq je)⟩

theorem group_restrictions (hd : M.mem d s.P.X) (ia : M.mem i s.P.a)
    (pr : IU4102.succ k i) (sub : M.sub H (alphabet (bookOf s h) d k)) :
    ∃ p, IU4103.maps p M.omega M.omega ∧
      (∀ m : N M, IU4102.val p m.v (firstRestricted s H d d k i m).v) ∧
      ∀ m n : N M, InGroup p m.v n.v ↔ Restricted s H d d k i m n := by
  obtain ⟨p,gp,rd⟩ := graph_exact M.omega (P:=IU4102.el M.omega)
    (first_restricted_code s H d d k i (Num.norm (V.root M))).v (fun _ _ => N.ok _)
  have yes (m : N M) : IU4102.val p m.v (firstRestricted s H d d k i m).v :=
    (rd _ _).mpr ⟨m.ok,by rw [asN_v]⟩
  refine ⟨p,gp,yes,fun m n => ?_⟩
  rw [← first_restricted_eq s h hd ia pr sub]
  exact ⟨fun ⟨_,mu,nu⟩ => N.ext ((IU4103.unique gp (yes m) mu).trans (IU4103.unique gp nu (yes n))),
    fun e => ⟨_,yes m,e.symm ▸ yes n⟩⟩

theorem Pairing.grouped (act : Actual s h D₀) (pair : Pairing s h d t k c c')
    (ia : M.mem i s.P.a) (pr : IU4102.succ k i) :
    ∃ p, IU4103.maps p M.omega M.omega ∧
      (∀ m n : N M, InGroup p m.v n.v ↔ Restricted s (shared (bookOf s h) d t k) d d k i m n) ∧
      ClassBits (prepared (bookOf s h) d) i c p ∧ (¬ Private (bookOf s h) d t k → IU4101.inj p) := by
  have sub : M.sub (shared (bookOf s h) d t k) (alphabet (bookOf s h) d k) :=
    fun _ a => ((shared_iff _ _ _ _ _).mp a).1
  obtain ⟨p,gp,_,eq⟩ := group_restrictions s h pair.prior.left ia pr sub
  refine ⟨p,gp,eq,Pairing.classBits s h act pair ia pr gp (fun m n => (eq m n).mp),?_⟩
  intro one m n v mv nv
  let a : N M := ⟨m,(IU4103.typed gp mv).1⟩
  let b : N M := ⟨n,(IU4103.typed gp nv).1⟩
  exact congrArg N.v ((singleton_unique s h act pair.prior.left ia pr one).mp
    ((eq a b).mp ⟨v,mv,nv⟩))

#print axioms link_answer
#print axioms restricted_link
#print axioms Pairing.link
#print axioms Pairing.linkWithin
#print axioms Pairing.classBits
#print axioms Pairing.crossBits
#print axioms first_restricted_spec
#print axioms first_restricted_eq
#print axioms group_restrictions
#print axioms Pairing.grouped
end IU4102PreparedSplit
