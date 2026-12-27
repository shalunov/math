import IU611Reply

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open IU16410
noncomputable section
namespace IU611.Hjorth
universe u
open IU611.L IU611.Martin
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y B : M.obj}


variable {R : M.obj → M.obj → Prop}

def Stop (M : Sets.{u}) [ZF M] (B g : M.obj) (R : M.obj → M.obj → Prop) (x i : M.obj) :=
  ∃ p n, p = readWord (M:=M) (IU823FO.asN (machine M) i) ∧
    n = (IU823FO.lo (IU823FO.asN (machine M) i)).v ∧
    ∀ j, M.mem j M.omega → ¬ Playable M B g R x p n j

theorem wordD {i p : α → M.obj} (hp : E.V p) (hi : E.V i) :
    D E (fun a => p a = readWord (M:=M) (IU823FO.asN (machine M) (i a))) :=
  translate (IU823FO.V.eq (A:=ctx E) (IU823FO.V.var hp) (wordVar (IU823FO.Num.norm (IU823FO.V.var (A:=ctx E) hi))))

theorem lengthD {i p : α → M.obj} (hp : E.V p) (hi : E.V i) :
    D E (fun a => p a = (IU823FO.lo (IU823FO.asN (machine M) (i a))).v) :=
  translate (IU823FO.V.eq (A:=ctx E) (IU823FO.V.var hp) (IU823FO.Num.norm (IU823FO.V.var (A:=ctx E) hi)).lo.v)

theorem stopDef (B g : M.obj) (dr : DefRel M R) : DefRel M (Stop M B g R) := by
  apply D.binary
  unfold Stop Playable
  repeat' first | apply wordD | apply lengthD | apply two dr | apply D.agree | foStep

theorem wordMatches (hp : Baire M p) (n : Num M) :
    L.Agree M n.v p (readWord (M:=M) (IU823FO.tab n (IU823FO.val (machine M) p))) := by
  have u := graphOfMap hp
  have w := (wordInside (M:=M) (IU823FO.tab n (IU823FO.val (machine M) p))).graph
  apply (agreeIff hp (mapOfGraph w) n.ok).mpr
  intro i hi
  let j : Num M := ⟨i,omegaTrans M _ n.ok _ hi⟩
  have k : IU823FO.Inside (IU823FO.val (machine M) p) := ⟨_,u⟩
  exact (graphApp u j).trans ((congrArg IU823FO.N.v
    (IU823FO.look_tab k (n:=n) (i:=j) hi)).symm.trans (graphApp w j).symm)

theorem stopExists (dr : DefRel M R) (hb : Space M B) (mg : M.Map g B B)
    (hg : Causal M B g false) (win : ∀ p, M.mem p B → ¬ GuessPay M R a p (M.app g p))
    (hx : M.mem x a) : ∃ i, M.mem i M.omega ∧ Stop M B g R x i := by
  obtain ⟨p,n,hp,hn,l⟩ := blocked dr hb mg hg win hx
  let N : Num M := ⟨n,hn⟩
  let i := IU823FO.tab N (IU823FO.val (machine M) p)
  refine ⟨i.v,i.ok,?_⟩
  unfold Stop
  rw [IU823FO.asN_v,IU823FO.lo_tab]
  refine ⟨_,_,rfl,rfl,?_⟩
  intro j hj h
  have m := mapOfGraph (wordInside (M:=M) i).graph
  have u := (hb _).mp hp
  apply l _ hj
  refine playableMove hb ((hb _).mpr m) hp hn ?_ h
  intro k hk
  have b := omegaTrans M _ hn _ hk
  rw [getMap m b,getMap u b]
  exact ((agreeIff u m hn).mp (wordMatches u N) k hk).symm

theorem moveAt (hb : Space M B) (hp : M.mem p B) (hn : M.mem n M.omega)
    (hj : M.mem j M.omega) :
    ∃ y, M.mem y B ∧ L.Agree M n p y ∧ M.atPair y n j := by
  have m := (hb _).mp hp
  obtain ⟨y,l,u⟩ := updateStack m hj n
  refine ⟨_,(hb _).mpr l,(agreeIff m l hn).mpr ?_,?_⟩
  · intro i hi
    exact ((u _ (omegaTrans M _ hn _ hi)).2 (fun e => irreflexive n (e ▸ hi))).symm
  rw [←(u _ hn).1 rfl]
  exact (l.2 _ hn).2

def Discerns (M : Sets.{u}) (a : M.obj) (R : M.obj → M.obj → Prop) :=
  ∀ x y, M.mem x a → M.mem y a → (∀ i, M.mem i M.omega → (R x i ↔ R y i)) → x = y

theorem stopUnique (hb : Space M B) (mg : M.Map g B B) (sep : Discerns M a R)
    (hx : M.mem x a) (hy : M.mem y a) (u : Stop M B g R x i) (v : Stop M B g R y i) : x = y := by
  obtain ⟨_,_,rfl,rfl,w⟩ := u
  obtain ⟨_,_,rfl,rfl,t⟩ := v
  apply sep x y hx hy
  intro j hj
  let I := IU823FO.asN (machine M) i
  have h := (IU823FO.lo I).ok
  obtain ⟨p,hp,e,k⟩ := moveAt hb ((hb _).mpr (mapOfGraph (wordInside (M:=M) I).graph)) h hj
  have m := (mg.2 _ hp).2
  have l := (((hb _).mp (mg.2 _ hp).1).2 _ h).2
  have p1 : ¬ (R x j ↔ M.app (M.app g p) (IU823FO.lo I).v = M.empty) :=
    fun f => w j hj ⟨_,_,_,hp,e,k,m,l,f⟩
  have p2 : ¬ (R y j ↔ M.app (M.app g p) (IU823FO.lo I).v = M.empty) :=
    fun f => t j hj ⟨_,_,_,hp,e,k,m,l,f⟩
  by_cases b : M.app (M.app g p) (IU823FO.lo I).v = M.empty
  · exact ⟨fun a => False.elim (p1 ⟨fun _ => b,fun _ => a⟩),
      fun a => False.elim (p2 ⟨fun _ => b,fun _ => a⟩)⟩
  exact ⟨fun _ => Classical.byContradiction fun e => p2
      ⟨fun r => False.elim (e r),fun r => False.elim (b r)⟩,
    fun _ => Classical.byContradiction fun e => p1
      ⟨fun r => False.elim (e r),fun r => False.elim (b r)⟩⟩

theorem guessCountable (ad : AD M) (dr : DefRel M R) (sep : Discerns M a R)
    (o : M.Ordinal d) (h : M.AtMost a d) : M.AtMost a M.omega := by
  obtain ⟨B,hb⟩ := powerMaps M.omega M.omega
  obtain ⟨e,he,k⟩ := binarySet B (guessDef dr a)
  rcases ad _ hb _ he with ⟨f,m,l,w⟩|⟨g,m,l,w⟩
  · exact False.elim (firstCannotWin ad hb dr o h m l
      (fun _ hp => (k _ _ (m.2 _ hp).1 hp).mp (w _ hp)))
  have win : ∀ p, M.mem p B → ¬ GuessPay M R a p (M.app g p) :=
    fun _ hp u => w _ hp ((k _ _ hp (m.2 _ hp).1).mpr u)
  exact selectLeast (omegaOrdinal M) (stopDef B g dr)
    (fun _ hx => stopExists dr hb m l win hx)
    (fun _ _ _ hx hy _ => stopUnique hb m sep hx hy)

theorem odCountable {u : M.obj} (ad : AD M) (dr : DefRel M R) (sep : Discerns M a R)
    (h : ∀ x, M.mem x a → OD M u v x) : M.AtMost a M.omega := by
  obtain ⟨_,o,k⟩ := odRank h
  exact guessCountable ad dr sep o k

end IU611.Hjorth
