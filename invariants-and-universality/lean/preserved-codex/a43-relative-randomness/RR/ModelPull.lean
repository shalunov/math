import RR.ModelReadRecord

/-! Positive compilation of every level of the joint test. A certificate
holds one oracle prefix and a table of rule witnesses for all its bits.
Only their positive requests are exposed to the input set. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Consumer
universe u
variable {M : Model.{u}}
open Classical Computes Listing Joint
set_option maxHeartbeats 2800000
set_option maxRecDepth 4500
variable {O X Y R r s : Real M} {g : Real M → Real M} {a b f : Fn M} {v w n : N M}

def Subword (v w : N M) :=
  ∀ i, i < lo v → ∃ j, j < lo w ∧ look v i = look w j

theorem subwordPC (u : Computes (Null M) a) (t : Computes (Null M) b) :
    Check (Null M) (fun i => Subword (a i) (b i)) := by
  unfold Subword
  apply checkEvery _ u.left
  apply checkSome _ (t.ap ident.left).left
  exact Check.eq ((u.ap ident.left.left).look ident.left.right)
    ((t.ap ident.left.left).look ident.right)

theorem shown_sub (u : Subword v w) (h : Shows w X) : Shows v X := by
  intro i l
  obtain ⟨j,t,e⟩ := u i l
  rw [e]
  exact h j t

theorem bundle (u : Inside f) (h : ∀ i, i < n → Shows (f i) X) :
    ∃ w, Shows w X ∧ ∀ i, i < n → Subword (f i) w := by
  by_cases o : ∃ i, bit X i = 1
  · obtain ⟨a,b⟩ := o
    obtain ⟨m,c⟩ := finite_bound (f:=fun i => lo (f i))
      (graph_exists ((FnV.fixed u).call (Num.norm (V.root M))).lo) n
    let q := fun t => if lo t < n ∧ hi t < lo (f (lo t)) then look (f (lo t)) (hi t) else a
    have d : Inside q := by
      let t := Num.norm (V.root M)
      have y := (FnV.fixed u).call t.lo
      exact graph_exists (Num.cond ((t.lo.lt (Num.const n)).and (t.hi.lt y.lo))
        (y.look t.hi) (Num.const a))
    refine ⟨tab (S (cp n m)) q,?_,?_⟩
    · intro t l
      rw [lo_tab] at l
      rw [look_tab d l]
      unfold q
      split
      · rename_i e
        exact h _ e.1 _ e.2
      exact b
    intro i l j k
    have z := ltS.mpr (cpMono (.inr l) (ll (.inr k) (c i l)))
    exact ⟨cp i j,by rwa [lo_tab],by rw [look_tab d z]; simp only [q,lo_cp,hi_cp,l,k,and_self,ite_true]⟩
  refine ⟨tab 0 (bit X),?_,fun i l j t => (o ⟨_,h i l j t⟩).elim⟩
  intro j t
  rw [lo_tab] at t
  exact (lt0 j t).elim

/-- Positive obligations for all entries of a numerical word. -/
def Batch (p : Op M) (v t w : N M) :=
  ∀ i, i < lo v → p.live (cp (look v i) (look t i)) ∧
    Subword (p.need (cp (look v i) (look t i))) w

theorem batchPC (p : Op M) (u : Computes (Null M) a) (d : Computes (Null M) b)
    (z : Computes (Null M) f) : Check (Null M) (fun i => Batch p (a i) (b i) (f i)) := by
  unfold Batch
  apply checkEvery _ u.left
  have t := ((u.ap ident.left).look ident.right).pair ((d.ap ident.left).look ident.right)
  exact (p.test.pre t).both (subwordPC (p.asks.ap t) (z.ap ident.left))

theorem batch_iff (p : Op M) (v : N M) (X : Real M) :
    Shows v (Listing.run p X) ↔ ∃ t w, Batch p v t w ∧ Shows w X := by
  constructor
  · intro h
    obtain ⟨t,g⟩ := finite_witness (P:=fun i j => Fires p X (look v i) j)
      (fun i j => firesD p (RV.const _) ((Num.const _).look i) j)
      (lo v) (fun i l => (listed _ _ _).mp (h _ l))
    let f := fun i => p.need (cp (look v i) (look t i))
    have d : Inside f := (p.asks.ap (((kon v).look ident).pair ((kon t).look ident))).1
    obtain ⟨w,b,c⟩ := bundle d (X:=X) (n:=lo v) (fun i l => (g i l).2)
    exact ⟨t,w,fun i l => ⟨(g i l).1,c i l⟩,b⟩
  rintro ⟨t,w,d,b⟩ i l
  exact (listed _ _ _).mpr ⟨look t i,(d i l).1,shown_sub (d i l).2 b⟩

def queries (v : N M) := tab (lo v) (fun i => cp i (bool (look v i)))

theorem queriesPC (u : Computes (Null M) a) : Computes (Null M) (fun i => queries (a i)) :=
  Computes.tab (r:=fun i j => cp j (bool (look (a i) j))) u.left
    (ident.right.pair ((u.ap ident.left).look ident.right).bool)

theorem queries_spec (v : N M) (X : Real M) :
    Shows (queries v) (Listing.graph X) ↔ InCyl X v := by
  have d : Inside (fun i => cp i (bool (look v i))) :=
    (ident (o:=Null M) |>.pair ((kon v).look ident).bool).1
  unfold Shows queries
  rw [lo_tab]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro h
  rw [look_tab d h,graph_spec,lo_cp,hi_cp]

/-- The output is itself a numerical code for an open test. The construction
does not inspect X or rely on the reader p being total on exceptional inputs. -/
def pull (p : Op M) : Op M where
  live z :=
    let v := lo (hi z)
    let w := hi (lo z)
    lo v = lo w ∧ Accept (sample v) (lo (lo z)) w ∧
    Batch p (queries v) (lo (hi (hi z))) (hi (hi (hi z)))
  need z := hi (hi (hi z))
  test := (Check.eq ident.right.left.left ident.left.right.left).both
    ((accept_check (O:=blank M) ident.right.left ident.left.left ident.left.right).both
      (batchPC p (queriesPC ident.right.left) ident.right.right.left ident.right.right.right))
  asks := ident.right.right.right

theorem pull_mark {p : Op M} (d : Listing.run p X = Listing.graph Y) (j w : N M) :
    Mark (Listing.run (pull p) X) j w ↔
      ∃ v, lo v = lo w ∧ InCyl Y v ∧ Accept (sample v) j w := by
  rw [Mark,← bit_one,listed]
  simp only [Hits,Fires,pull,lo_cp,hi_cp]
  constructor
  · rintro ⟨t,⟨e,b,c⟩,g⟩
    refine ⟨lo t,e,(queries_spec _ _).mp ?_,b⟩
    rw [← d,batch_iff]
    exact ⟨_,_,c,g⟩
  rintro ⟨v,e,b,c⟩
  have h := (queries_spec v Y).mpr b
  rw [← d,batch_iff] at h
  obtain ⟨t,w,k,l⟩ := h
  exact ⟨cp v (cp t w),by simp only [lo_cp,hi_cp]; exact ⟨⟨e,c,k⟩,l⟩⟩

theorem pull_same {p : Op M} (d : Listing.run p X = Listing.graph Y) (j w : N M) :
    Mark (Listing.run (pull p) X) j w ↔ Mark (Joint.test Y) j w := by
  rw [pull_mark d,Joint.mark]
  constructor
  · rintro ⟨v,e,b,t⟩
    have u := b.same (sample_mem v)
    rw [e] at u
    exact (accept_local u _).mpr t
  exact fun a => ⟨Cyl Y (lo w),lo_tab _ _,own _ _,
    (accept_local (agreeCyl (sample_mem _)) _).mp a⟩

theorem pull_spec {p : Op M} (d : Listing.run p X = Listing.graph Y) :
    Budget (Listing.run (pull p) X) ∧
    (∀ j n, charge (Listing.run (pull p) X) j n = charge (Joint.test Y) j n) ∧
    ∀ r, MartinLof Y r ↔ ¬AllOpen (Listing.run (pull p) X) r := by
  have u (j n) : charge (Listing.run (pull p) X) j n = charge (Joint.test Y) j n := by
    apply congrArg count
    funext w
    simp only [Hit,pull_same d]
  refine ⟨fun j n => ?_,u,fun r => ?_⟩
  · rw [u]
    exact Joint.paid (Joint.mark _) j n
  rw [Joint.test_exact]
  simp only [AllOpen,OpenAt,pull_same d]

end RR.Internal.Consumer
