import MartinLR.Weighted.Universal
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}

open Shift
variable {L K : Table M} {D : Real M} {G : Fn M} {e C : N M}

def Codes (X : Real M) (L : Table M) (e : N M) :=
  ∀ n l j, listed (verified X e) (cp n (cp l j)) ↔ j < increment L n l

def Below (L K : Table M) (k : N M) :=
  ∀ n s, ∃ t, stretch (L n s) t ≤ stretch (K n t) (plus k s)

theorem exists_code (u : Semimeasure X L) : ∃ e, Codes X L e := by
  have h := Check.lt (ident (o:=bit X)).right.right (u.compInc ident.left ident.right.left)
  obtain ⟨e,z⟩ := IU8114.Finite.compile h
  refine ⟨e,fun n l j => ?_⟩
  change IU8114.Finite.Out X e (cp n (cp l j)) 0 ↔ _
  simpa only [hi_cp,lo_cp,zero_test] using z (cp n (cp l j)) 0

theorem coded_units (u : Semimeasure X L) (c : Codes X L e) (n l : N M) :
    units (listed (verified X e)) n l = increment L n l := by
  have d : LocalPred M (listed (verified X e)) := (verifies X e).localAll
  have h := tally_card (P:=fun j => listed (verified X e) (cp n (cp l j)))
    (fun j => d ((Num.const _).cp ((Num.const _).cp j))) (pow (S l))
  have r : (fun j => listed (verified X e) (cp n (cp l j)) ∧ j < pow (S l)) =
      (fun j => j < increment L n l) := by
    funext j
    rw [c]
    exact propext ⟨And.left,fun z => ⟨z,tll z (u.units n l)⟩⟩
  rw [r] at h
  exact h.eq (segment_card _)

theorem coded_value (u : Semimeasure X L) (c : Codes X L e) (n t : N M) :
    allocation (listed (verified X e)) n t = L n t := by
  rw [allocation,show units (listed (verified X e)) n = increment L n from
    funext (coded_units u c n),u.recombine]

theorem affordable_valid (u : Semimeasure X L) (c : Codes X L e) (t : N M) :
    affordable X e t := by
  have v := verifies X e
  apply ll _ (u.bound t t)
  apply sigma_mono (rawPC (X:=X) (kon e) ident (kon t)).1 (u.comp.read ident (kon t)).1
  intro n _
  rw [←coded_value u c]
  exact alloc_mono (v.localSeen t) v.localAll _ _ fun _ ⟨j,_,l⟩ => ⟨j,l⟩

theorem visible_valid (u : Semimeasure X L) (c : Codes X L e) (a : n < t) :
    bank X e n t = raw X e n t := by
  obtain ⟨s,r⟩ := apart (Sle.mpr a)
  rw [r,sp,bank_s,ite_eq_left (affordable_valid u c _),
    ite_eq_left (ltS.mpr (leP _ _))]

theorem eventual_valid (u : Semimeasure X L) (c : Codes X L e) (n s : N M) :
    ∃ t, stretch (L n s) t ≤ stretch (bank X e n t) s := by
  have v := verifies X e
  obtain ⟨t,r,z⟩ := v.catches n s
  let k := plus t (S n)
  have h : L n s ≤ allocation (seen (verified X e) k) n s := by
    rw [←coded_value u c]
    apply collect_mono (unitsIn v.localAll _) (unitsIn (v.localSeen _) _)
    intro i h
    apply units_mono v.localAll (v.localSeen _)
    intro j l a
    obtain ⟨p,g,b⟩ := z i h j l a
    exact ⟨p,tll g (leP _ _),b⟩
  have f : Effective X (allocation (seen (verified X e) k)) := by
    apply collectPC (F:=fun i => units (seen (verified X e) k) (lo i)) ident.right
    apply tallyPC (T:=fun i j => seen (verified X e) k (cp (lo (lo i)) (cp (hi i) j)))
      _ (stretchPC (kon 1) ident.right.succ)
    exact v.scans (kon _) (ident.left.left.left.pair (ident.left.right.pair ident.right))
  refine ⟨k,?_⟩
  rw [visible_valid u c (Sle.mp (leQ _ _))]
  exact ll (stretch_mono _ h) (rise_of_step f (alloc_step (v.localSeen _)) n _ _ (ll r (leP _ _)))

/-- One program gives the same constant over all oracles on which it
correctly enumerates a semimeasure. -/
theorem uniform_domination (u : Semimeasure X L) (c : Codes X L e) :
    Below L (universal X) (S e) := by
  intro n s
  obtain ⟨t,h⟩ := eventual_valid u c n s
  refine ⟨plus (S e) t,?_⟩
  rw [stretch_assoc,stretch_swap (L n s),stretch_assoc,stretch_swap (universal X n _)]
  exact stretch_mono _ (ll h (stretch_mono _ (component X _ _ _)))

theorem Semimeasure.raise (u : Semimeasure X L) (r : TLe X Y) : Semimeasure Y L :=
  ⟨Computes.trans r u.comp,u.empty,u.incr,u.bound⟩
theorem domination (u : Semimeasure X L) (r : TLe X Y) :
    ∃ k, Below L (universal Y) k := by
  obtain ⟨e,c⟩ := exists_code (u.raise r)
  exact ⟨_,uniform_domination (u.raise r) c⟩

theorem costs_scale (l : Semimeasure X L) (k : Semimeasure Y K)
    (g : Inside G) (D : Real M) (e : N M) (d : Below L K e) (h s : N M) :
    ∃ t, stretch (sigma h (cost L D G s)) t ≤
      stretch (sigma h (cost K D G t)) (plus e s) := by
  let P := fun n t => stretch (L n s) t ≤ stretch (K n t) (plus e s)
  have q : SeqDef M P := fun a b => (stretchD (l.comp.atD a (Num.const _)) b).le
    (stretchD (k.comp.atD a b) (Num.const _))
  obtain ⟨t,u⟩ := simultaneous q h (fun i _ => d i s)
    (fun _ _ _ a b => scale_trans b (k.rise _ _ _ a))
  refine ⟨t,?_⟩
  rw [←sigma_scale _ (l.comp.costIn g D _),←sigma_scale _ (k.comp.costIn g D _)]
  apply sigma_mono (scale_inside _ (l.comp.costIn g D _)) (scale_inside _ (k.comp.costIn g D _))
  intro n r
  unfold cost
  rw [times_comm,times_comm (look _ _) (K _ _),←times_shift,←times_shift,times_comm,
    times_comm (stretch (K _ _) _)]
  exact left_mono _ (u n r)

theorem cheaper (l : Semimeasure X L) (k : Semimeasure Y K) (g : Inside G)
    (d : Below L K e) (b : Summable K D G C) :
    Summable L D G (stretch C e) := by
  intro h s
  obtain ⟨t,u⟩ := costs_scale l k g D e d h s
  have r := ll u (stretch_mono _ (b h t))
  rw [stretch_swap C,stretch_assoc C] at r
  exact cancel_stretch r

def FiniteCost (X D : Real M) (G : Fn M) := ∃ C, Summable (universal X) D G C

theorem monotone (r : TLe X Y) (g : Inside G) (u : FiniteCost Y D G) : FiniteCost X D G := by
  obtain ⟨e,h⟩ := domination (uni_semi X) r
  obtain ⟨C,k⟩ := u
  exact ⟨_,cheaper (uni_semi X) (uni_semi Y) g h k⟩

theorem equivalent (r : TLe X Y) (s : TLe Y X) (g : Inside G) :
    FiniteCost X D G ↔ FiniteCost Y D G :=
  ⟨monotone s g,monotone r g⟩

end MartinLR.Weighted
