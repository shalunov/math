import MartinLR.Transfer.Certificate

/-! First alternative at a fixed oracle. Compute the finite score
reports from strict tape prefixes. For almost every attaining tape
every guess program has only boundedly many successor defects. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

open RR.Internal.Cubical
open RR.Internal.Consumer (splice splice_bit)
namespace Codes
open SignStream Counting
variable {o : BitOrder M} {k f : Fn M} {i j n l w e : N M} {x y z r s t : Real M}

theorem lane_splice (j : N M) (x y : Real M) (i) :
    lane i (splice x y j) = if i=j then y else lane i x := by
  split
  · subst i
    exact RR.Internal.Consumer.splice_same _ _ _
  exact RR.Internal.Consumer.splice_other _ _ (by assumption)

theorem splice_graph (u : Inside k) (h : Increasing k)
    (a : Affine.graph k (overwrite k j x s) z y)
    (b : Affine.graph k (overwrite k j x r) z t) :
    Affine.graph k (overwrite k j x r) z (splice y (lane j t) j) := by
  intro i
  rw [lane_splice]
  by_cases v : i=j
  · rw [ite_eq_left v,v];exact b j
  have e := a i
  rw [different u h v] at e
  rw [ite_eq_right v,different u h v];exact e

theorem indexed_rate (v : 3≤i) (j) : plus (Defects.cost i j) (S (S j)) = rate i j := by
  have c : (2:N M) ≤ 3 := le_of_lt (next 2)
  have q : j+2≤4*i+4*j := by
    rw [show 4*i+4*j=(j+i)+(i+i+i+j+j+j) by grind]
    exact ll (monoR j (ll c v)) (leP _ _)
  rw [comm,show S (S j)=j+2 by simp only [succ_add];grind,
    Defects.cost,cut_eq q]
  simp only [rate,ev,plus_eq];grind

theorem miss_splice (o : BitOrder M) (i j w) (y : Real M) :
    Local (lo w) (fun b => Miss o i j w (splice y b j)) := by
  intro a b e
  apply missL
  intro l g
  have h : hi l ≤ l := by simpa only [full_pair] using cpR (lo l) (hi l)
  rw [splice_bit,splice_bit,e _ (llt h g)]

theorem certificate_price (o : BitOrder M) (u : Inside k) (h : Increasing k)
    (v : Inside f) (z : Real M) (e i j w) :
    Thin (Certified o k f z e i j w) (Defects.cost i j) := by
  let E := Certified o k f z e i j w
  have q : Region M E := fun r => certifiedD _ u v _ (Num.const _) (Num.const _)
    (Num.const _) (Num.const _) r
  apply sign_law (z:=lane j z) u h j q (cert_open _ u h _ _ _ _ _ _)
  intro x
  by_cases active : ∃ s, E (overwrite k j x s)
  · obtain ⟨s,a⟩ := active
    obtain ⟨y,b⟩ := Affine.graph_total u (overwrite k j x s) z
    let d := report k f e i j (overwrite k j x s)
    let C := fun t => Miss o i j d (splice y t j)
    have c : Region M C := by
      intro Γ A X t
      let l := Num.norm (V.last A)
      exact missD o (Num.const i) (Num.const j) (Num.const d)
        (FnV.tape (Num.cond (l.lo.eq (Num.const _)) (bitD t.up l.hi) (bitD (RV.const _) l)))
    refine ⟨C,lo d,c,miss_splice _ _ _ _ _,?_,fun r v => ?_⟩
    · rw [indexed_rate a.1]
      exact row_price _ _ _ _ _
    have p := a.2.1.trans v.2.1.symm
    rw [stream u h,stream u h] at p
    have t := same_report k f e i j (before_slot u h x j (FirstJump.Minima.Internal.rank_eq_agree p))
    obtain ⟨b',g⟩ := Affine.graph_total u (overwrite k j x r) z
    obtain ⟨_,m⟩ := cert_graph v (splice_graph u h b g)
    rw [← t] at m
    refine ⟨lane j b',m,?_⟩
    have d := g j
    rw [stream u h] at d
    exact unclipped d (cert_graph v g).1
  exact ⟨fun _ => False,0,fun _ => D.no _,fun _ _ _ => id,empty_price (fun _ => id) _,
    fun s g => (active ⟨s,g⟩).elim⟩


theorem null (ad : AD M) (o : BitOrder M) (u : Inside k) (h : Increasing k)
    (v : Inside f) (z : Real M) (m : N M) :
    Thin (Defects.Exceptional (Certified o k f z)) m :=
  Defects.exceptional_null ad (certifiedD o u v z)
    (fun e i j w _ => certificate_price o u h v z e i j w) _

def Eventually (o : BitOrder M) (k f : Fn M) (r y : Real M) :=
  ∀ e, ∃ l, ∀ i, l<i → ∀ j, ¬Miss o i j (report k f e i j r) y

theorem bounded (u : Inside k) (g : Affine.graph k r z y) (p : MartinLof x y)
    (l : ¬Defects.Exceptional (Certified o k f z) r) : Eventually o k f r y := by
  intro e
  have a : ¬Defects.Late (Certified o k f z) e r := fun v => l ⟨e,v⟩
  obtain ⟨n,q⟩ := Classical.not_forall.mp a
  refine ⟨plus n 3,fun i u' j t => ?_⟩
  exact q ⟨i,llt (leP _ _) u',certify u (ll (leQ _ _) (le_of_lt u')) g p t⟩

open Pool
open RR.Internal (Positive)
theorem first_alternative (ad : AD M) (o : BitOrder M)
    {K : Real M → Real M → Prop}
    (u : Computes (bit x) k) (h : Increasing k)
    (c : JointClass x K) (e : ∃ r, Pool.Domain K r)
    (sections : ∀ r, Pool.Domain K r → MartinLof x r ∧
      ∃ t, o.rows.Minimum (K r) t ∧ MartinLof (join x r) t) :
    ∃ z, MartinLof x z ∧ ∀ f, Inside f → Positive (fun r =>
      MartinLof (join x z) r ∧ MartinLof (join x r) z ∧
      ∃ y, o.rows.Minimum (K r) y ∧ MartinLof (join x r) y ∧
        Affine.graph k r z y ∧ Eventually o k f r y) := by
  obtain ⟨z,_,q,_,p,l⟩ := Affine.common_input o u h c e sections
  refine ⟨z,q,fun f v => ?_⟩
  obtain ⟨j,t⟩ := p
  refine ⟨S j,fun g => t ?_⟩
  apply (g.either (null ad o u.1 h v z (S j))).sub
  intro r a
  by_cases b : Defects.Exceptional (Certified o k f z) r
  · exact .inr b
  obtain ⟨s,u',y,m,w,d⟩ := l r a
  exact .inl ⟨s,u',y,m,w,d,bounded u.1 d w b⟩

end Codes
end MartinLR.Transfer
