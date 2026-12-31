import MartinLR.Grid.FixedCosts
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 440000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B V F G H R : Fn M}

open MartinLR.Hyp Engine
variable {P : Engine M} {δ : Fn M} {β ρ h : N M}

variable {C : Course M}

namespace Board
variable {D : Board C}

variable (D : Board C)
def beforeState (i) := dataAt (D.V i)
def afterState (i) := leaf C.f C.g (cp (nodeAt (D.V i)) (D.beforeState i))
def dataTail (x : N M) := hi (hi x)
def previousTail (i : N M) :=
  if i = 0 then dataTail D.initial else dataTail (D.afterState (pred i))
def Linked (i : N M) :=
  lo (D.V i) = 1 ∧ Walk.limit (D.beforeState i) = D.lim ∧
    dataTail (D.beforeState i) = D.previousTail i
def AtEntry (x v : N M) :=
  ∃ j, D.V j = v ∧ Walk.limit x = D.lim ∧ dataTail x = D.previousTail j ∧
    ∀ i, i < j → D.Linked i ∧ D.left i < rank C.Z (D.depth i)
def Returned (y : N M) :=
  ∃ j, D.Terminal j ∧ dataTail y = dataTail (D.afterState j) ∧ D.Linked j ∧
    ∀ i, i < j → D.Linked i ∧ D.left i < rank C.Z (D.depth i)

theorem beforePC : Computes C.o D.beforeState := D.vPC.right.right.left
theorem afterPC : Computes C.o D.afterState :=
  C.run.leaf.ap (D.vPC.right.left.pair D.beforePC)
theorem previousPC : Computes C.o D.previousTail :=
  (Check.eq ident (kon 0)).choose (kon _) (D.afterPC.ap ident.prev).right.right
theorem linkedD {I : Γ → N M} (i : Num A I) : IU823FO.D A (fun z => D.Linked (I z)) := by
  let b := (FnV.fixed D.beforePC.1).call i
  exact (((FnV.fixed D.vPC.1).call i).lo.eq (Num.const _)).and
    ((b.hi.hi.hi.hi.lo.eq (Num.const _)).and
    (b.hi.hi.eq ((FnV.fixed D.previousPC.1).call i)))
theorem prevD {I : Γ → N M} (j : Num A I) :
    IU823FO.D A (fun z => ∀ i, i < I z → D.Linked i ∧ D.left i < rank C.Z (D.depth i)) := by
  let i := Num.norm (IU823FO.V.last A)
  exact IU823FO.D.allN ((i.lt j.up).imp ((D.linkedD i).and
    (((FnV.fixed D.aPC.1).call i).lt (rankD (RV.const _) ((FnV.fixed D.dPC.1).call i)))))

theorem entryD {I W : Γ → N M} (x : Num A I) (v : Num A W) :
    IU823FO.D A (fun z => D.AtEntry (I z) (W z)) := by
  let j := Num.norm (IU823FO.V.last A)
  apply IU823FO.D.exN
  apply IU823FO.D.and (((FnV.fixed D.vPC.1).call j).eq v.up)
  apply IU823FO.D.and (x.up.hi.hi.hi.hi.lo.eq (Num.const _))
  exact (x.up.hi.hi.eq ((FnV.fixed D.previousPC.1).call j)).and (D.prevD j)

theorem returnedD {I : Γ → N M} (y : Num A I) :
    IU823FO.D A (fun z => D.Returned (I z)) := by
  let j := Num.norm (IU823FO.V.last A)
  apply IU823FO.D.exN
  apply IU823FO.D.and (((FnV.fixed D.aPC.1).call j).eq (rankD (RV.const _) ((FnV.fixed D.dPC.1).call j)))
  apply IU823FO.D.and (y.up.hi.hi.eq ((FnV.fixed D.afterPC.1).call j).hi.hi)
  exact (D.linkedD j).and (D.prevD j)

def tracking : Flow C where
  p := D.baseDepth
  r := D.exp
  h := D.ht
  prior _ _ x v := D.AtEntry x v
  final y _ := D.Returned y
  priorD := fun _ _ x v => D.entryD x v
  finalD := fun y _ => D.returnedD y
  forward := by
    rintro _ _ _ _ x y _ _ g ⟨j,q,h,v,r⟩
    exact ⟨j,q,by unfold Walk.limit at h ⊢;rw [←g.2];exact h,g.2.symm.trans v,r⟩
  after := by
    rintro _ _ _ g ⟨j,h,v,r⟩
    exact ⟨j,h,g.2.symm.trans v,r⟩
  record := by
    rintro c x t _ _ _ ⟨j,q,h,v,r⟩
    obtain ⟨a,b,_,_,g⟩ := data_fields q
    have t' : D.beforeState j = x := by simp only [beforeState,q,dataAt,visit,hi_cp,lo_cp]
    have z : D.Linked j := ⟨by rw [q,visit,lo_cp],by rw [t'];exact h,by rw [t'];exact v⟩
    have w : D.afterState j = leaf C.f C.g (cp c x) := by rw [afterState,t',g]
    constructor
    · intro l
      refine ⟨S j,?_,(log_entry C.f C.g c x).2.2.2.1.trans h,?_,fun i s => ?_⟩
      · rw [nextV,q,continueAt]
        simp only [visit,nodeAt,dataAt,trail,sizeAt,rightAt,dAt,aAt,lo_cp,hi_cp,leaf_at,Walk.close]
      · rw [previousTail,ite_eq_right (sn _),pred_s,w]
      rcases ltS.mp s with rfl|l'
      · exact ⟨z,by rw [a,b];exact l⟩
      exact r i l'
    exact fun l => ⟨j,by rw [Terminal,a,b];exact l,by rw [w],z,r⟩

theorem tracked (a : Ends C.Z (recent D.init))
    (q : C.O.Reaches (visit D.top D.initial 0) (done y 0)) (z : D.Last j) :
    dataTail y = dataTail (D.afterState j) ∧ ∀ i, i ≤ j → D.Linked i := by
  have g := Flow.solve D.tracking (lo D.top) (hi D.top) D.initial 0
  rw [full_pair] at g
  have l : addr D.top = rank C.Z (dep D.top) := root_ends a D.exp
  have b : D.AtEntry D.initial (C.P.go (visit D.top D.initial 0)) :=
    ⟨0,start C.active.stepPC.1 _,by
      simp only [initial,prepare,Walk.limit,lo_cp,hi_cp,Walk.power,lim,baseDepth,depthAt],
      by rw [previousTail,ite_eq_left rfl],fun _ t => False.elim (lt0 _ t)⟩
  obtain ⟨v,r,w⟩ := g D.rootDeep (.inl l) b
  have h : D.Returned v := w.2 l
  rw [Ops.unique C.run r q] at h
  obtain ⟨m,t,s,e,u⟩ := h
  have eq : m = j := by
    rcases total m j with (p|p)|p
    · exact p
    · exact False.elim (ne_of_lt (z.2.2 _ p).2 t)
    exact False.elim (ne_of_lt (u _ p).2 z.2.1)
  subst m
  refine ⟨s,fun i t => ?_⟩
  rcases t with rfl|p
  · exact e
  exact (u i p).1
end Board
end Schedule.Replay
end MartinLR.Grid
