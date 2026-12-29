import RR.ModelReader

/-! A cylinder of a failure code also gives an output horizon.
Consistency of a partial selector holds everywhere when the selector
is single-valued and total outside a small set. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Consumer
universe u
variable {M : Model.{u}}
open Classical Computes Listing
set_option maxHeartbeats 2700000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M} {i j : Γ → N M}
variable {B R X r L H : Real M} {p q : Op M} {n k w : N M}

def Consistent (p : Op M) (R : Real M) :=
  ∀ r i k l, Hits p (data R r) (cp i k) → Hits p (data R r) (cp i l) → k = l

theorem consistency (d : Small L) (s : ∀ x, ¬AllOpen L x → Single p R x) :
    Consistent p R := by
  intro r i k l h g
  obtain ⟨n,u⟩ := ((hits_open R p (cp i k)).both (hits_open R p (cp i l))) r ⟨h,g⟩
  obtain ⟨y,m,v⟩ := meet_good d r n
  obtain ⟨_,_,e⟩ := s y v i
  exact (e _ (u y m).1).trans (e _ (u y m).2).symm

theorem sound_column (h : Consistent p R) (r : Real M) (z : N M)
    (b : bit (Listing.run (readColumn p) (data R r)) z = 1) :
    bit (Listing.graph (selected p R r)) z = 1 := by
  obtain ⟨t,u⟩ := (listed _ _ _).mp b
  obtain ⟨a,c⟩ := (column_rule _ _ _ _ _).mp u
  have v : Hits p (data R r) (cp (lo z) (indexAt p R r (lo z))) :=
    (min_spec (P:=fun i => Hits p (data R r) (cp (lo z) i))
      (fun i => hitsD p (RV.const _) ((Num.const _).cp i)) ⟨_,_,a⟩).1
  rw [graph_spec,selected_bit,h _ _ _ _ v ⟨_,a⟩,c]

def Timed (B R : Real M) (q p : Op M) (j n : N M) (x : Real M) :=
  ∃ w, lo w ≤ n ∧ Hits (pull q) (data B x) (cp j w) ∧
    Shows (queries w) (Listing.run (readColumn p) (data R x))

theorem timedD (B R : Real M) (q p : Op M) (a : Num A i) (b : Num A j) (v : RV A x) :
    D A (fun z => Timed B R q p (i z) (j z) (x z)) := by
  apply D.exN
  let w := Num.norm (V.last A)
  have d := (FnV.fixed (queriesPC ident (M:=M)).1).call w
  exact (w.lo.le b.up).and ((hitsD (pull q) (dataD B v.up) (a.up.cp w)).and
    (showsD d (runD (readColumn p) (dataD R v.up))))

theorem timed_code (B R : Real M) (q p : Op M) (l : N M) :
    ∃ H, (∀ j x, OpenAt H j x ↔ FailedAt B R q p j x) ∧
      ∀ j n x, stage H j n x → l ≤ n ∧ Timed B R q p j n x := by
  let T := fun j w => l ≤ lo w ∧ ∀ x : Real M, InCyl x w → Timed B R q p j (lo w) x
  let f := Num.norm (V.root M)
  let x := RV.view (V.last (base M))
  obtain ⟨U,e⟩ := mark_set T (by
    apply D.and ((Num.const _).le f.hi.lo)
    apply allR
    exact (inCylD x f.hi.up).imp (timedD B R q p f.lo.up f.hi.lo.up x))
  refine ⟨U,fun j a => ⟨?_,?_⟩,?_⟩
  · rintro ⟨w,b,c⟩
    obtain ⟨v,_,u,y⟩ := ((e _ _).mp b).2 a c
    exact ⟨v,u,y⟩
  · rintro ⟨w,u,v⟩
    obtain ⟨n,h⟩ := ((hits_open B (pull q) (cp j w)).both
      (batch_open R (readColumn p) (queries w))) a ⟨u,v⟩
    let t := plus l (plus n (lo w))
    refine ⟨_,(e _ _).mpr ?_,own a t⟩
    unfold T
    rw [show lo (Cyl a t) = t by rw [Cyl,lo_tab]]
    exact ⟨leP _ _,fun y g => ⟨w,ll (leQ _ _) (leQ _ _),
      h y ((agreeCyl g).mono (ll (leP _ _) (leQ _ _)))⟩⟩
  rintro j n a ⟨w,u,b,c⟩
  obtain ⟨z,h⟩ := (e _ _).mp b
  obtain ⟨v,m,y⟩ := h _ c
  exact ⟨ll z u,v,ll m u,y⟩

theorem timed_hit (h : Consistent p R) (t : Timed B R q p k n r) :
    stage (readings (pull q) B r) k n (selected p R r) := by
  obtain ⟨v,l,u,y⟩ := t
  refine ⟨v,l,bit_one.mp ((listed _ _ _).mpr u),(queries_spec _ _).mp ?_⟩
  exact fun _ b => sound_column h _ _ (y _ b)

theorem outside_small (d : Small L) (s : ∀ x, ¬AllOpen L x → Single p R x) (k : N M) :
    Thin (fun x => ¬Single p R x) k :=
  ⟨L,d k,fun x h => (not_not.mp (fun v => h (s x v)) : AllOpen L x) k⟩

end RR.Internal.Consumer
