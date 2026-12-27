import ChartParam874
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 150000
set_option maxRecDepth 500
open IU16410 IU823FO Classical
noncomputable section
universe u
namespace IU874.Link
variable {B : Model.{u}} {Γ : Type u} {A : Ctx B Γ}
variable {p q : Fn B} {n : N B}
open IU862.Native.Arithmetic IU862.Native.Iteration IU882
variable {k i j m : N B}

variable {I X Y U T R C Z F W H L e x y g : B.obj}
variable (z : ZF B.toSets)

structure Rows (B : Model.{u}) (I e : B.obj) (k : N B) : Prop where
  pos : 0 < k
  mp : B.Map e I k.v
  inj : B.InjOn e I
  onto : B.Onto e I k.v

structure Blocks (B : Model.{u}) (k : N B) (T L : B.obj) : Prop where
  small : B.sub T B.omega
  big : B.sub L B.omega
  cut : ∀ (i j : N B), i < k → (B.mem (slot k j i).v L ↔ B.mem j.v T)

theorem allBlocks (k : N B) : Blocks B k B.omega B.omega :=
  ⟨fun _ => id,fun _ => id,fun i j _ => iff_of_true (slot k j i).ok j.ok⟩

include z in
theorem nBlocks (h : 0 < k) (n : N B) : Blocks B k n.v (times k n).v :=
  ⟨z.omega_trans _ n.ok,z.omega_trans _ (times k n).ok,fun _ _ hi => slot_cut h hi⟩

def rowNo (B : Model.{u}) (e a : B.obj) := asN B (read B e a)

def loc (k : N B) (e a j : B.obj) := (slot k (asN B j) (rowNo B e a)).v

theorem dloc {a j : Γ → B.obj} (k : N B) (e : B.obj)
    (da : V A a) (dj : V A j) : V A (fun t => loc k e (a t) (j t)) :=
  ((numTimes (Num.const k) (Num.norm dj)).add (Num.norm ((V.const e).rd da))).v

include z
theorem row_no (r : Rows B I e k) (h : B.mem x I) :
    (rowNo B e x).v = B.app e x ∧ rowNo B e x < k := by
  let i : N B := ⟨B.app e x,z.omega_trans _ k.ok _ (r.mp.2 _ h).1⟩
  have g : rowNo B e x = i := by rw [rowNo, IU823FO.read,pick_spec (p:=B.atPair e x) (r.mp.2 _ h).2 (fun _ g => (z.app_eq r.mp g).symm)]; exact asN_v i
  rw [g]
  exact ⟨rfl,(r.mp.2 _ h).1⟩

theorem loc_in (r : Rows B I e k) (b : Blocks B k T L) (a : B.mem x I) (t : B.mem y T) :
    B.mem (loc k e x y) L := by
  let j : N B := ⟨y,b.small _ t⟩
  change B.mem (loc k e x j.v) L
  rw [loc,asN_v]
  exact (b.cut _ j (row_no z r a).2).mpr t

theorem loc_unique (r : Rows B I e k) (b : Blocks B k T L)
    {w v : B.obj} (a : B.mem x I) (t : B.mem y T) (c : B.mem w I) (s : B.mem v T)
    (q : loc k e x y = loc k e w v) : x = w ∧ y = v := by
  obtain ⟨f,d⟩ := row_no z r a
  obtain ⟨g,u⟩ := row_no z r c
  let i : N B := ⟨y,b.small _ t⟩
  let j : N B := ⟨v,b.small _ s⟩
  obtain ⟨l,m⟩ := slot_inj (n:=asN B y) (m:=asN B v) r.pos d u (N.ext q)
  exact ⟨r.inj _ _ a c (f.symm.trans ((congrArg N.v m).trans g)),
    congrArg N.v ((asN_v i).symm.trans (l.trans (asN_v j)))⟩

theorem loc_onto (r : Rows B I e k) (b : Blocks B k T L) (t : B.mem x L) :
    ∃ a j, B.mem a I ∧ B.mem j T ∧ x = loc k e a j := by
  let n : N B := ⟨x,b.big _ t⟩
  obtain ⟨j,i,h,g⟩ := slots r.pos n
  obtain ⟨a,u,q⟩ := r.onto _ h
  have p := N.ext (x:=rowNo B e a) (y:=i) ((row_no z r u).1.trans q)
  refine ⟨a,j.v,u,(b.cut _ _ h).mp ?_,?_⟩
  · rw [← g]; exact t
  · rw [loc,p,asN_v,← g]

#print axioms nBlocks
#print axioms loc_in
#print axioms loc_unique
#print axioms loc_onto
end IU874.Link
