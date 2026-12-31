import MartinLR.Wang.Rules
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Wang
open MartinLR.Hyp RR.Internal
open IU8114.Finite
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 5500
variable {s f : Fn M} {x y b g r : Real M} {n m i j k e t u v w : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}

variable {o a z : Real M} {p q c d l h : Fn M} {u₁ u₂ : N M}
variable {B C L : Γ → N M} {Z : Γ → Real M}
open Computes

open Hyp.Portable

variable {T R : N M → N M → N M → Prop}

/-- An index for an arbitrary existential test on finite prefixes of
a varying right tape, with a fixed left tape. -/
theorem compileOpen (d : Tri x T) :
    ∃ e, ∀ z j, Halts (join x z) (cp e j) ↔ ∃ v n, T j v (Cyl z n) := by
  have right : U x (fun z => bit z) := by
    apply (Portable.read _ _ _ (kon 1) (kon 0) ident).cong
    intro z i
    exact ite_eq_right nz
  have t : U x (fun z a => Cyl z (hi (hi a))) :=
    U.tab (r:=fun z _ => bit z) ident.right.right (right.ap (fixed ident.right))
  obtain ⟨e,u⟩ := ((fixed (show Computes (bit x) _ from
    d ident.left ident.right.left ident.right.right)).ap
    ((fixed ident.left).pair ((fixed ident.right.left).pair t))).2
  refine ⟨e,fun z j => ?_⟩
  have a (k) : Out (join x z) e (cp j k) 0 ↔ T j (lo k) (Cyl z (hi k)) := by
    rw [u]
    simp only [lo_cp,hi_cp,zero_test]
  constructor
  · rintro ⟨k,b,c⟩
    rw [lo_cp,hi_cp] at c
    exact ⟨_,_,(a _).mp ⟨_,b,c⟩⟩
  rintro ⟨v,n,h⟩
  obtain ⟨t,b,c⟩ := (a (cp v n)).mpr (by rw [lo_cp,hi_cp];exact h)
  exact ⟨cp t (cp v n),by simp only [HaltCert,lo_cp,hi_cp];exact ⟨b,c⟩⟩

def LocalRead (o : Real M) (R : N M → N M → N M → Prop) (e i w k b j : N M) :=
  if Lt o (lo j) i then
    ∃ v, v < k ∧ lo (hi v) ≤ lo b ∧
      Witness o R e j (bit (sample w) j) v (sample b)
  else bit (sample w) j = 0

def Sim (o : Real M) (T R : N M → N M → N M → Prop) (p v b : N M) :=
  let w := lo v
  let j := lo (hi p)
  Level (lo w) w ∧ T j (hi (hi p)) w ∧
    ∀ l, l < lo w → LocalRead o R (lo p) (lo j) w (hi v) b l

theorem simPC (u : TLe o x) (d : Tri x T) (r : Tri x R) : Tri x (Sim o T R) := by
  intro p v b g h f
  apply (levelPC h.left.left h.left).both
  apply (d g.right.left g.right.right h.left).both
  apply checkEvery _ h.left.left
  have a := g.ap ident.left
  have w := h.ap ident.left
  have m := f.ap ident.left
  apply selectPC (check_lt u ident.right.left a.right.left.left) _
    (Check.eq (samplePC w.left ident.right) (kon 0))
  apply checkSome _ w.right
  exact (Check.le ident.right.right.left (m.ap ident.left).left).both
    (witnessPC r u (a.ap ident.left).left ident.left.right
      (samplePC (w.ap ident.left).left ident.left.right) ident.right (m.ap ident.left))

def Acts (o a z : Real M) (R : N M → N M → N M → Prop) (e i : N M) :=
  ∀ j, lo j = i → ∀ b, bit a j = b ↔ ∃ v, Witness o R e j b v z

theorem actsD (d : Tri x R) (o a z : Real M) (e : N M) : LocalPred M (Acts o a z R e) := by
  intro Γ A I i
  apply D.allN
  let j := Num.norm (V.last A)
  apply D.imp (j.lo.eq i.up);apply D.allN
  let b := Num.norm (V.last A.up)
  apply D.iff ((bitD (RV.const _) j.up).eq b)
  apply D.exN
  exact witnessD d _ _ j.up.up b.up (Num.norm (V.last A.up.up)) (RV.const _)

theorem sim_iff (h : Well o) (r : Tri x R)
    (ih : ∀ l, Lt o l (lo j) → Acts o a z R e l) (b : N M) :
    (∃ v n, Sim o T R (cp e (cp j b)) v (Cyl (lower o z (lo j)) n)) ↔
      ∃ n, T j b (Cyl (lower o a (lo j)) n) := by
  let i := lo j
  simp only [Sim,lo_cp,hi_cp]
  constructor
  · rintro ⟨v,n,l,t,p⟩
    let w := lo v
    have eq : Agree (sample w) (lower o a i) (lo w) := by
      intro k q
      have y := p k q
      unfold LocalRead at y
      by_cases u : Lt o (lo k) i
      · rw [ite_eq_left u,Cyl,lo_tab] at y
        obtain ⟨v',_,c,g,f⟩ := y
        rw [lowerBit u]
        exact ((ih _ u k rfl _).mpr ⟨v',g,(fits_lower h u c).mp f⟩).symm
      rw [ite_eq_right u] at y
      exact y.trans (lowerZero u a).symm
    have v' : w = Cyl (lower o a i) (lo w) := ((level_iff _ _).mp l).trans (cyl_eq eq)
    exact ⟨lo w,v' ▸ (show T j b w from t)⟩
  rintro ⟨n,t⟩
  let y := lower o a i
  let w := Cyl y n
  let P := fun k v => Lt o (lo k) i → Witness o R e k (bit (sample w) k) v z
  have dd : RelD M P :=
    fun k v => (ltD (RV.const _) k.lo (Num.const _)).imp
      (witnessD r _ _ k (bitD (RV.const _) k) v (RV.const _))
  have live (k) (l : k < lo w) : ∃ v, P k v := by
    have g := (fits_cyl o (lo k) y n k l (.inl rfl)).symm
    by_cases p : Lt o (lo k) i
    · obtain ⟨v,a⟩ := (ih _ p k rfl _).mp ((lowerBit p a).symm.trans g)
      exact ⟨v,fun _ => a⟩
    exact ⟨0,fun u => (p u).elim⟩
  obtain ⟨m,q⟩ := bounded (P:=P) dd _ live
  refine ⟨cp w m,m,by rw [lo_cp]; exact ⟨y,by unfold w;rw [Cyl,lo_tab];rfl⟩,by rw [lo_cp];exact t,?_⟩
  rw [lo_cp,hi_cp]
  intro k l
  unfold LocalRead
  split
  · rename_i p
    obtain ⟨v,c,g⟩ := q k l
    have vv := (ll (lo_le (hi v)) (ll (show hi v ≤ v from by have t := cpR (lo v) (hi v);rw [lohi] at t;exact t) (.inr c)))
    have u := g p
    exact ⟨v,c,by rw [Cyl,lo_tab];exact vv,u.1,(fits_lower h p vv).mpr u.2⟩
  rename_i p
  exact (fits_cyl o (lo k) y n k l (.inl rfl)).trans (lowerZero p a)

theorem recursive_reader (h : Full o) (u : TLe o x) (d : Tri x T) (r : Tri x R)
    (v : Decision o a T) (q : Negative o x z R) :
    ∃ e, ∀ i, Acts o a z R e i := by
  obtain ⟨e,c⟩ := compileOpen (T:=Sim o T R) (simPC u d r)
  refine ⟨e,fun i => h.1.ind (P:=Acts o a z R e) (actsD r _ _ _ _) ?_ i (h.2.1 _)⟩
  rintro i _ ih j rfl b
  rw [v]
  have eq (d : N M) : (¬∃ n, T j (cp b d) (Cyl (lower o a (lo j)) n)) ↔
      ∃ w, R (lo j) (askAt e j (cp b d)) w ∧ Fits o (lo j) w z := by
    rw [← q,askAt,c,sim_iff h.1 r ih]
  constructor
  · rintro ⟨k,l⟩
    obtain ⟨w,t,g⟩ := (eq k).mp l
    exact ⟨cp k w,by rw [Witness,lo_cp,hi_cp];exact ⟨t,g⟩⟩
  rintro ⟨k,t,g⟩
  exact ⟨lo k,(eq _).mpr ⟨hi k,t,g⟩⟩


theorem search_graph {Q : N M → N M → N M → Prop}
    (d : Check s (fun k => Q (lo k) (lo (hi k)) (hi (hi k))))
    (h : ∀ j b, f j = b ↔ ∃ v, Q j b v) : Computes s f := by
  let P := fun i j => Q i (lo j) (hi j)
  let g := fun i => minim (P i)
  have v (i) : IU823FO.Machine.Smallest (P i) (g i) := by
    apply min_spec
    · intro Γ A I j
      simpa only [lo_cp,hi_cp] using d.localPred ((Num.const i).cp j)
    obtain ⟨w,a⟩ := (h i _).mp rfl
    exact ⟨cp (f i) w,by unfold P;rw [lo_cp,hi_cp];exact a⟩
  have c : Computes s g := by
    apply Computes.search d
    intro i
    simp only [lo_cp,hi_cp,zero_test]
    exact ⟨(v i).1,fun j l q => (v i).2 _ l (zero_test.mp q)⟩
  exact c.left.cong fun i => ((h i _).mpr ⟨_,(v i).1⟩).symm

theorem masked_reader {P : N M → Prop} {b y : Real M}
    (u : TLe o x) (r : Tri x R) (p : Check (bit x) P)
    (down : ∀ i j, P i → Lt o j i → P j)
    (src : ∀ j, P (lo j) → bit b j = bit a j)
    (off : ∀ j, ¬P (lo j) → bit b j = 0)
    (dst : ∀ j, P (lo j) → bit y j = bit z j)
    (v : ∀ i, Acts o a z R e i) : TLe b (join x y) := by
  let Q := fun j t k => if P (lo j) then Witness o R e j t k y else t = 0
  apply search_graph (Q:=Q)
  · have l := join_l x y
    have h := Computes.trans l u
    apply selectPC (Computes.trans l (p.pre ident.left.left)) _
      (Check.eq ident.right.left (kon 0))
    apply Check.both (Computes.trans l (r ident.left.left ((kon e).pair ((kon e).pair
      (ident.left.pair (ident.right.left.pair ident.right.right.left)))) ident.right.right.right))
    apply checkEvery _ ident.right.right.right.left
    apply impliesPC (throughPC h ident.left.left.left ident.right.left)
    exact Check.eq (samplePC ident.left.right.right.right ident.right)
      (Computes.ap (join_r _ _) ident.right)
  intro j t
  by_cases d : P (lo j)
  · rw [src j d,v _ j rfl]
    apply exists_congr
    intro k
    unfold Q;rw [ite_eq_left d,Witness,Witness]
    apply and_congr_right
    intro _
    have a (i) (c : Through o (lo j) (lo i)) : bit y i = bit z i :=
      dst _ (c.elim (fun l => l.symm ▸ d) (down _ _ d))
    exact ⟨fun q i l c => (q i l c).trans (a i c).symm,
      fun q i l c => (q i l c).trans (a i c)⟩
  simp only [Q,d,ite_false,off j d]
  exact ⟨fun w => ⟨0,w.symm⟩,fun ⟨_,w⟩ => w.symm⟩

theorem reduce (h : Full o) (u : TLe o x) (d : Tri x T) (r : Tri x R)
    (v : Decision o a T) (q : Negative o x z R) : TLe a (join x z) := by
  obtain ⟨_,l⟩ := recursive_reader h u d r v q
  exact masked_reader (P:=fun _ => (0:N M) = 0) u r (Check.eq (kon 0) (kon 0))
    (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ p => (p rfl).elim) (fun _ _ => rfl) l

theorem reduce_before (h : Full o) (u : TLe o x) (d : Tri x T) (r : Tri x R)
    (v : Decision o a T) (q : Negative o x z R) (k : N M) :
    TLe (lower o a k) (join x (lower o z k)) := by
  obtain ⟨_,l⟩ := recursive_reader h u d r v q
  exact masked_reader (P:=fun i => Lt o i k) u r (check_lt u ident (kon _))
    (fun _ _ a b => h.1.1.2.2.1 _ _ _ b a) (fun _ p => lowerBit p _)
    (fun _ p => lowerZero p _) (fun _ p => lowerBit p _) l

end MartinLR.Wang
